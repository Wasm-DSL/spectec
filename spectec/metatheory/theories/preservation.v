From Stdlib Require Import List String NArith.
From mathcomp Require Import ssreflect ssrfun ssrnat ssrbool seq eqtype.
From MetaSpectec Require Import syntax env subst numerics utils semantics reduction typing.
Import ListNotations.
Open Scope env_scope.
Set Implicit Arguments.
Unset Strict Implicit.

(* TYPE PRESERVATION

   The structure of a proof that every single-step relation of semantics.v
   preserves typing (the mutual fixpoint pres_typ ... pres_clause), with the
   cases that are not proved left as admit.  Each admitted case is marked
   with the kind of gap it falls into:

   FALSE     the case is false as the DSL stands (sub_counterexample; and
             Ok_path/SLICE types a slice by its element type).
   SUBST     needs an instance of the substitution lemma (typing is stable
             under a well-typed substitution) beyond those stated, admitted,
             under THE SUBSTITUTION LEMMA.
   MATCHINV  the match invariant ok_argmatch is per pair; instantiating a
             clause needs ok_args on both sides of the whole argument list.
   ARGS      an argument step changes the substitution that ok_args threads
             into the later parameter types; needs eq_typ between types
             under step-related substitutions.
   PARAMS    a parameter step changes the environment of the later
             parameters; needs context conversion for parameter bindings.
   CONV      a pulled or pushed variable changes its type to an eq_typ one;
             needs context conversion for variable bindings.
   BINDER    the premise steps under binders whose parameter environment
             can bind TYP/DEF/GRAM parameters, so env_to_store of the typing
             environment differs from the store of the step.
   DEPTUP    dependent tuple types: the type of a component or projection
             mentions the other components, which change under the step.
   WEAKEN    needs weakening by a fresh variable (Fresh_id says nothing
             about the term).
   FIELDS    field/case lookup up to eq_typ, and distinct atoms in the
             expanded definition.
   SUBTYP    Sub_typ is not closed under eq_typ and has no inversion for
             ITER/TUP; Ok_exp/SUB does not give Ok_typ of the target.
   MATCH     Ok_exp/MATCH types the clauses in E ++ $paramenv(p* ) and
             gives MATCH that type in E (the DSL gap in dsl-issues.txt).
   PREMS     bookkeeping of the environments that premises bind.
   PATTERN   decomposing a value against a pattern: needs generation
             lemmas on both sides of an expmatch.
   REGULAR   needs regularity (a typed expression has a well-formed type).

   Assumptions:
   - confluence of type reduction (typ_confluent), which makes eq_typ
     transitive and gives the generation lemmas (gen_* );
   - ok_store s: the definitions of the store are well typed;
   - three admitted auxiliary lemmas (ok_bindsubst_empty, ok_subst_empty,
     expand_typ_step), each with a note on what its proof needs. *)

Section Preservation.

Definition typ_confluent (s : store) : Prop :=
  forall t t1 t2,
    reduce_typ s t (Some t1) -> reduce_typ s t (Some t2) ->
    exists t3, reduce_typ s t1 (Some t3) /\ reduce_typ s t2 (Some t3).

Hypothesis confluence : forall s, typ_confluent s.

(* Type reduction and equivalence *)

Lemma reduce_typ_trans s t u ou :
  reduce_typ s t (Some u) -> reduce_typ s u ou -> reduce_typ s t ou.
Proof.
  move=> H; remember (Some u) as o eqn:Ho; move: Ho.
  induction H as [s t|s t t' ot Hst Hr IH|s t Hst] => Ho Hu.
  - by case: Ho => ->.
  - exact: rt_step Hst (IH Ho Hu).
  - by [].
Qed.

Lemma eq_typ_refl s t : eq_typ s t t.
Proof. exact: eqt_rule (rt_refl s t) (rt_refl s t). Qed.

Lemma eq_typ_sym s t1 t2 : eq_typ s t1 t2 -> eq_typ s t2 t1.
Proof. move=> H; inversion H as [? ? ? t' H1 H2]; exact: eqt_rule H2 H1. Qed.

Lemma eq_typ_trans s t1 t2 t3 : eq_typ s t1 t2 -> eq_typ s t2 t3 -> eq_typ s t1 t3.
Proof.
  move=> H12 H23.
  inversion H12 as [? ? ? a H1a H2a]; inversion H23 as [? ? ? b H2b H3b]; subst.
  have [c [Hac Hbc]] := @confluence s _ _ _ H2a H2b.
  exact: eqt_rule (reduce_typ_trans H1a Hac) (reduce_typ_trans H3b Hbc).
Qed.

Lemma reduce_typ_irred s t u :
  (forall o, ~ step_typ s t o) -> reduce_typ s t (Some u) -> u = t.
Proof.
  move=> Hirr H; inversion H; subst => //.
  by case: (Hirr _ H0).
Qed.

Lemma num_irred s nt o : ~ step_typ s (NumT nt) o.
Proof. by move=> H; inversion H. Qed.

Lemma bool_irred s o : ~ step_typ s BoolT o.
Proof. by move=> H; inversion H. Qed.

Lemma eq_typ_num s nt1 nt2 : eq_typ s (NumT nt1) (NumT nt2) -> nt1 = nt2.
Proof.
  move=> H; inversion H as [? ? ? t' H1 H2]; subst.
  rewrite (reduce_typ_irred (@num_irred s nt1) H1) in H2.
  by case: (reduce_typ_irred (@num_irred s nt2) H2).
Qed.

Lemma reduce_typ_iter s t it u :
  reduce_typ s (IterT t it) (Some u) ->
  exists t', u = IterT t' it /\ reduce_typ s t (Some t').
Proof.
  move=> H; remember (IterT t it) as T eqn:HT; remember (Some u) as o eqn:Ho.
  move: t HT Ho.
  induction H as [s T|s T T' ot Hst Hr IH|s T Hst] => t HT Ho; subst.
  - case: Ho => <-; exists t; split => //; exact: rt_refl.
  - inversion Hst; subst.
    match goal with H : option_map _ ?ot = Some _, H' : step_typ _ _ ?ot |- _ =>
      case: ot H' H => [t''|] Ht /= Hm; last by discriminate end.
    case: Hm => Hm; subst.
    have [t' [-> Ht']] := IH t'' erefl erefl.
    by exists t'; split => //; exact: rt_step Ht Ht'.
  - by [].
Qed.

Lemma reduce_typ_iter_cong s t t' it :
  reduce_typ s t (Some t') -> reduce_typ s (IterT t it) (Some (IterT t' it)).
Proof.
  move=> H; remember (Some t') as o eqn:Ho; move: Ho.
  induction H as [s t|s t t'' ot Hst Hr IH|s t Hst] => Ho.
  - case: Ho => ->; exact: rt_refl.
  - apply: rt_step (IH Ho).
    exact: (stt_iter_ctx s _ it (Some _) Hst).
  - by [].
Qed.

Lemma eq_typ_iter_inv s t1 t2 it1 it2 :
  eq_typ s (IterT t1 it1) (IterT t2 it2) -> it1 = it2 /\ eq_typ s t1 t2.
Proof.
  move=> H; inversion H as [? ? ? u H1 H2]; subst.
  have [u1 [Hu Hu1]] := reduce_typ_iter H1; subst.
  have [u2 [Hu Hu2]] := reduce_typ_iter H2.
  case: Hu => ? ?; subst.
  by split => //; exact: eqt_rule Hu1 Hu2.
Qed.

Lemma eq_typ_iter s t1 t2 it : eq_typ s t1 t2 -> eq_typ s (IterT t1 it) (IterT t2 it).
Proof.
  move=> H; inversion H as [? ? ? u H1 H2]; subst.
  exact: eqt_rule (@reduce_typ_iter_cong s _ _ it H1) (@reduce_typ_iter_cong s _ _ it H2).
Qed.

Lemma conv env e t t' :
  ok_exp env e t -> eq_typ (env_to_store env) t t' -> ok_exp env e t'.
Proof. move=> H Heq; exact: oke_conv H (eq_typ_sym Heq). Qed.

(* Generation lemmas: a derivation of  ok_exp env e t  is a syntax-directed
   rule for e, followed by conversions, which collapse to one eq_typ by
   transitivity.  In each lemma the conversion case is closed by gen_conv. *)

Ltac gen_conv :=
  match goal with
  | IH : ?a = ?b -> _, He : ?a = ?b, Heq : eq_typ _ ?t ?t' |- _ =>
    let Hih := fresh "Hih" in pose proof (IH He) as Hih; clear IH;
    decompose [ex and] Hih;
    repeat (match goal with |- exists _, _ => eexists end);
    repeat (match goal with |- _ /\ _ => split end);
    first [ eapply eq_typ_trans; [exact Heq | eassumption] | eassumption ]
  end.

Notation st env := (env_to_store env).

Definition num_typ (n : il_num) : numtyp :=
  match n with
  | NatE _ => NatT
  | IntE _ => IntT
  | RatE _ => RatT
  | RealE _ => RealT
  end.

Lemma ok_num env n : ok_exp env (NumE n) (NumT (num_typ n)).
Proof. case: n => ? /=; constructor. Qed.

Lemma gen_bool env b t : ok_exp env (BoolE b) t -> eq_typ (st env) t BoolT.
Proof.
  move=> H; remember (BoolE b) as E eqn:HE; induction H; try discriminate.
  - exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_num env n t : ok_exp env (NumE n) t -> eq_typ (st env) t (NumT (num_typ n)).
Proof.
  move=> H; remember (NumE n) as E eqn:HE; induction H; try discriminate.
  1-4: by case: HE => <-; exact: eq_typ_refl.
  gen_conv.
Qed.

Lemma gen_un_bool env op e t :
  ok_exp env (UnE (BoolUnop op) e) t -> eq_typ (st env) t BoolT.
Proof.
  move=> H; remember (UnE (BoolUnop op) e) as E eqn:HE; induction H; try discriminate.
  - exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_un_num env op e t :
  ok_exp env (UnE (NumUnop op) e) t ->
  exists nt nt', ok_exp env e (NumT nt) /\ ok_numunop op nt nt' /\ eq_typ (st env) t (NumT nt').
Proof.
  move=> H; remember (UnE (NumUnop op) e) as E eqn:HE; induction H; try discriminate.
  - case: HE => <- <-; exists nt, nt'; split => //; split => //; exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_bin_bool env op e1 e2 t :
  ok_exp env (BinE (BoolBinop op) e1 e2) t -> eq_typ (st env) t BoolT.
Proof.
  move=> H; remember (BinE (BoolBinop op) e1 e2) as E eqn:HE; induction H; try discriminate.
  - exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_bin_num env op e1 e2 t :
  ok_exp env (BinE (NumBinop op) e1 e2) t ->
  exists nt1 nt2 nt, ok_exp env e1 (NumT nt1) /\ ok_exp env e2 (NumT nt2) /\
    ok_numbinop op nt1 nt2 nt /\ eq_typ (st env) t (NumT nt).
Proof.
  move=> H; remember (BinE (NumBinop op) e1 e2) as E eqn:HE; induction H; try discriminate.
  - case: HE => <- <- <-; exists nt1, nt2, nt; do 3 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_cmp env op e1 e2 t : ok_exp env (CmpE op e1 e2) t -> eq_typ (st env) t BoolT.
Proof.
  move=> H; remember (CmpE op e1 e2) as E eqn:HE; induction H; try discriminate.
  1,2: exact: eq_typ_refl.
  gen_conv.
Qed.

Lemma gen_opt env eo t :
  ok_exp env (OptE eo) t ->
  exists t0, option_forall (fun e => ok_exp env e t0) eo /\ ok_typ env t0 /\
    eq_typ (st env) t (IterT t0 I_OPT).
Proof.
  move=> H; remember (OptE eo) as E eqn:HE; induction H; try discriminate.
  - case: HE => <-; exists t; do 2 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_list env es t :
  ok_exp env (ListE es) t ->
  exists t0, List.Forall (fun e => ok_exp env e t0) es /\ ok_typ env t0 /\
    eq_typ (st env) t (IterT t0 I_STAR).
Proof.
  move=> H; remember (ListE es) as E eqn:HE; induction H; try discriminate.
  - case: HE => <-; exists t; do 2 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_lift env e t :
  ok_exp env (LiftE e) t ->
  exists t0, ok_exp env e (IterT t0 I_OPT) /\ eq_typ (st env) t (IterT t0 I_STAR).
Proof.
  move=> H; remember (LiftE e) as E eqn:HE; induction H; try discriminate.
  - case: HE => <-; exists t; split => //; exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_len env e t : ok_exp env (LenE e) t -> eq_typ (st env) t (NumT NatT).
Proof.
  move=> H; remember (LenE e) as E eqn:HE; induction H; try discriminate.
  - exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_mem env e1 e2 t : ok_exp env (MemE e1 e2) t -> eq_typ (st env) t BoolT.
Proof.
  move=> H; remember (MemE e1 e2) as E eqn:HE; induction H; try discriminate.
  - exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_cat env e1 e2 t :
  ok_exp env (CatE e1 e2) t ->
  exists t0, ok_exp env e1 t0 /\ ok_exp env e2 t0 /\ eq_typ (st env) t t0.
Proof.
  move=> H; remember (CatE e1 e2) as E eqn:HE; induction H; try discriminate.
  - case: HE => <- <-; exists t; do 2 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_acc env e p t :
  ok_exp env (AccE e p) t ->
  exists t0 t1, ok_exp env e t0 /\ ok_path env p t0 t1 /\ eq_typ (st env) t t1.
Proof.
  move=> H; remember (AccE e p) as E eqn:HE; induction H; try discriminate.
  - case: HE => <- <-; exists t, t'; do 2 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_upd env e1 p e2 t :
  ok_exp env (UpdE e1 p e2) t ->
  exists t1 t2, ok_exp env e1 t1 /\ ok_exp env e2 t2 /\ ok_path env p t1 t2 /\
    eq_typ (st env) t t1.
Proof.
  move=> H; remember (UpdE e1 p e2) as E eqn:HE; induction H; try discriminate.
  - case: HE => <- <- <-; exists t1, t2; do 3 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_ext env e1 p e2 t :
  ok_exp env (ExtE e1 p e2) t ->
  exists t1 t2, ok_exp env e1 t1 /\ ok_exp env e2 (IterT t2 I_STAR) /\
    ok_path env p t1 (IterT t2 I_STAR) /\ eq_typ (st env) t t1.
Proof.
  move=> H; remember (ExtE e1 p e2) as E eqn:HE; induction H; try discriminate.
  - case: HE => <- <- <-; exists t1, t2; do 3 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_iter env e it eps t :
  ok_exp env (IterE e it eps) t ->
  exists env' it' t0,
    ok_iter env it it' env' /\
    List.Forall (fun ep => ok_typ env (pull_typ ep)) eps /\
    List.Forall (fun ep => ok_exp env (pull_exp ep) (IterT (pull_typ ep) it')) eps /\
    ok_exp (env @@ many_vars (List.map (fun ep => (pull_id ep, pull_typ ep)) eps) @@ env') e t0 /\
    ok_typ env t0 /\ eq_typ (st env) t (IterT t0 it').
Proof.
  move=> H; remember (IterE e it eps) as E eqn:HE; induction H; try discriminate.
  - case: HE => <- <- <-; exists env', it', t; do 5 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_cvt env e nt1 nt2 t :
  ok_exp env (CvtE e nt1 nt2) t -> ok_exp env e (NumT nt1) /\ eq_typ (st env) t (NumT nt2).
Proof.
  move=> H; remember (CvtE e nt1 nt2) as E eqn:HE; induction H; try discriminate.
  - case: HE => <- <- <-; split => //; exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_sub env e t1 t2 t :
  ok_exp env (SubE e t1 t2) t ->
  ok_exp env e t1 /\ sub_typ env t1 t2 /\ eq_typ (st env) t t2.
Proof.
  move=> H; remember (SubE e t1 t2) as E eqn:HE; induction H; try discriminate.
  - case: HE => <- <- <-; do 2 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_if env e1 e2 e3 t :
  ok_exp env (IfE e1 e2 e3) t ->
  exists t0, ok_exp env e1 BoolT /\ ok_exp env e2 t0 /\ ok_exp env e3 t0 /\ eq_typ (st env) t t0.
Proof.
  move=> H; remember (IfE e1 e2 e3) as E eqn:HE; induction H; try discriminate.
  - case: HE => <- <- <-; exists t; do 3 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_match env args cs t :
  ok_exp env (MatchE args cs) t ->
  exists ps sbst t0, ok_args env args ps sbst /\ ok_params env ps /\
    List.Forall (fun c => ok_clause (env @@ paramenv ps) c ps t0) cs /\ eq_typ (st env) t t0.
Proof.
  move=> H; remember (MatchE args cs) as E eqn:HE; induction H; try discriminate.
  - case: HE => <- <-; exists ps, sbst, t; do 3 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

(* Paths: conversion only changes the source type *)

Lemma gen_path_root env t t' : ok_path env RootP t t' -> eq_typ (st env) t t'.
Proof.
  move=> H; remember RootP as P eqn:HP; induction H; try discriminate.
  - exact: eq_typ_refl.
  - exact: eq_typ_trans H0 (IHok_path HP).
Qed.

Lemma gen_path_the env p t t' :
  ok_path env (TheP p) t t' ->
  exists t0, ok_path env p t0 (IterT t' I_OPT) /\ eq_typ (st env) t t0.
Proof.
  move=> H; remember (TheP p) as P eqn:HP; induction H; try discriminate.
  - case: HP => <-; exists t; split => //; exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_path_idx env p e t t' :
  ok_path env (IdxP p e) t t' ->
  exists t0, ok_path env p t0 (IterT t' I_STAR) /\ ok_exp env e (NumT NatT) /\
    eq_typ (st env) t t0.
Proof.
  move=> H; remember (IdxP p e) as P eqn:HP; induction H; try discriminate.
  - case: HP => <- <-; exists t; do 2 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

(* Numerics *)

Definition rank (nt : numtyp) : nat :=
  match nt with NatT => 0 | IntT => 1 | RatT => 2 | RealT => 3 end.

Lemma sub_numtyp_rank nt1 nt2 : sub_numtyp nt1 nt2 -> rank nt1 <= rank nt2.
Proof. elim=> // a b c _ Hab _ Hbc; exact: leq_trans Hab Hbc. Qed.

Lemma numun_typ op n n' nt' :
  numun op n = Some n' -> ok_numunop op (num_typ n) nt' -> num_typ n' = nt'.
Proof.
  move=> Hn Hop; inversion Hop as [op0 nt Hint]; subst.
  move/sub_numtyp_rank: Hint.
  by case: op Hn {Hop}; case: n => [?|?|?|?] //= [<-].
Qed.

Lemma numbin_typ op n1 n2 n3 nt :
  op <> SubOp -> op <> DivOp ->
  numbin op n1 n2 = Some n3 -> ok_numbinop op (num_typ n1) (num_typ n2) nt ->
  num_typ n3 = nt.
Proof.
  move=> Hs Hd Hb Hop.
  destruct op; try congruence; destruct n1, n2; simpl in Hb; try discriminate.
  all: repeat match type of Hb with
    | context [if ?c then _ else _] => destruct c
    | context [match ?x with Some _ => _ | None => _ end] => destruct x
    end; try discriminate.
  all: injection Hb as <-; inversion Hop; reflexivity.
Qed.

Lemma numcvt_typ nt n n' : numcvt nt n = Some n' -> num_typ n' = nt.
Proof.
  move=> Hc; destruct nt, n; simpl in Hc; rewrite /int_to_nat_num in Hc.
  all: repeat match type of Hc with
    | context [if ?c then _ else _] => destruct c
    | context [match ?x with Some _ => _ | None => _ end] => destruct x
    | context [Q_to_Z ?q] => destruct (Q_to_Z q)
    end; simpl in Hc; try discriminate.
  all: rewrite /int_to_nat_num in Hc.
  all: repeat match type of Hc with
    | context [if ?c then _ else _] => destruct c
    end; try discriminate.
  all: by injection Hc as <-.
Qed.

Lemma num_cvt_typ nt n n' : num_cvt nt n (Some n') -> num_typ n' = nt.
Proof. move=> H; inversion H; subst; eapply numcvt_typ; eassumption. Qed.

(* Environments *)

Definition vars_only (X : il_env) : Prop :=
  TYPS X = StringMap.empty _ /\ DEFS X = StringMap.empty _ /\
  RELS X = StringMap.empty _ /\ GRAMS X = StringMap.empty _.

Lemma vars_only_empty : vars_only env_empty.
Proof. by []. Qed.

Lemma vars_only_app X Y : vars_only X -> vars_only Y -> vars_only (X @@ Y).
Proof.
  move=> [HT [HD [HR HG]]] [HT' [HD' [HR' HG']]].
  by rewrite /vars_only /append_env /= HT HD HR HG HT' HD' HR' HG'.
Qed.

Lemma vars_only_many xs : vars_only (many_vars xs).
Proof.
  elim: xs => [|[x t] xs IH] /=; first exact: vars_only_empty.
  exact: vars_only_app _ IH.
Qed.

Lemma store_app env X : vars_only X -> env_to_store (env @@ X) = env_to_store env.
Proof.
  case: env => ? ? ? ? ? ? [HT [HD [HR HG]]].
  by rewrite /env_to_store /append_env /= HT HD HR HG.
Qed.

Lemma ok_iter_vars env it it' env' : ok_iter env it it' env' -> vars_only env'.
Proof. by case. Qed.

Lemma append_env_empty_r env : env @@ env_empty = env.
Proof. by case: env. Qed.

Lemma paramenv_nil : paramenv [] = env_empty.
Proof. by []. Qed.

(* Lists *)

Lemma Forall_update A (P : A -> Prop) l n x :
  List.Forall P l -> P x -> List.Forall P (update l n x).
Proof.
  rewrite /update; elim: l n => [|a l IH] [|n] Hl Hx /=.
  - by constructor.
  - constructor => //; elim: n => [|n IHn] /=; by constructor.
  - inversion Hl; by constructor.
  - inversion Hl; constructor => //; exact: IH.
Qed.

Lemma Forall_nth A (P : A -> Prop) l n x :
  List.Forall P l -> List.nth_error l n = Some x -> P x.
Proof.
  move=> Hl Hn; move/List.Forall_forall: Hl; apply.
  exact: List.nth_error_In Hn.
Qed.

(* Replacement lemmas for the context rules: replacing a subterm by one
   with every type of the original keeps the type of the whole. *)

Ltac repl_conv :=
  match goal with
  | IH : ?a = ?b -> ?h -> _, HE : ?a = ?b, He : ?h, Heq : eq_typ _ _ _ |- _ =>
    exact: oke_conv (IH HE He) Heq
  end.

Ltac repl_rule :=
  match goal with
  | HE : _ = _ |- _ => injection HE; intros; subst; econstructor; eauto
  end.

Ltac repl_tac := intros He H; induction H; try discriminate; first [repl_conv | repl_rule].

Lemma repl_un env op e e' T :
  (forall t, ok_exp env e t -> ok_exp env e' t) ->
  ok_exp env (UnE op e) T -> ok_exp env (UnE op e') T.
Proof.
  move=> He H; remember (UnE op e) as E eqn:HE; move: He H; repl_tac.
Qed.

Ltac repl C :=
  let He := fresh "He" in let H := fresh "H" in let HE := fresh "HE" in
  intros He H; remember C as E eqn:HE; revert He H;
  intros He H; induction H; try discriminate; first [repl_conv | repl_rule].

Lemma repl_bin1 env op e1 e2 e1' T :
  (forall t, ok_exp env e1 t -> ok_exp env e1' t) ->
  ok_exp env (BinE op e1 e2) T -> ok_exp env (BinE op e1' e2) T.
Proof. repl (BinE op e1 e2). Qed.

Lemma repl_bin2 env op e1 e2 e2' T :
  (forall t, ok_exp env e2 t -> ok_exp env e2' t) ->
  ok_exp env (BinE op e1 e2) T -> ok_exp env (BinE op e1 e2') T.
Proof. repl (BinE op e1 e2). Qed.

Lemma repl_cmp1 env op e1 e2 e1' T :
  (forall t, ok_exp env e1 t -> ok_exp env e1' t) ->
  ok_exp env (CmpE op e1 e2) T -> ok_exp env (CmpE op e1' e2) T.
Proof. repl (CmpE op e1 e2). Qed.

Lemma repl_cmp2 env op e1 e2 e2' T :
  (forall t, ok_exp env e2 t -> ok_exp env e2' t) ->
  ok_exp env (CmpE op e1 e2) T -> ok_exp env (CmpE op e1 e2') T.
Proof. repl (CmpE op e1 e2). Qed.

Lemma repl_inj env t m e q e' T :
  (forall t, ok_exp env e t -> ok_exp env e' t) ->
  ok_exp env (CaseE t m e q) T -> ok_exp env (CaseE t m e' q) T.
Proof. repl (CaseE t m e q). Qed.

Lemma repl_lift env e e' T :
  (forall t, ok_exp env e t -> ok_exp env e' t) ->
  ok_exp env (LiftE e) T -> ok_exp env (LiftE e') T.
Proof. repl (LiftE e). Qed.

Lemma repl_len env e e' T :
  (forall t, ok_exp env e t -> ok_exp env e' t) ->
  ok_exp env (LenE e) T -> ok_exp env (LenE e') T.
Proof. repl (LenE e). Qed.

Lemma repl_mem1 env e1 e2 e1' T :
  (forall t, ok_exp env e1 t -> ok_exp env e1' t) ->
  ok_exp env (MemE e1 e2) T -> ok_exp env (MemE e1' e2) T.
Proof. repl (MemE e1 e2). Qed.

Lemma repl_mem2 env e1 e2 e2' T :
  (forall t, ok_exp env e2 t -> ok_exp env e2' t) ->
  ok_exp env (MemE e1 e2) T -> ok_exp env (MemE e1 e2') T.
Proof. repl (MemE e1 e2). Qed.

Lemma repl_cat1 env e1 e2 e1' T :
  (forall t, ok_exp env e1 t -> ok_exp env e1' t) ->
  ok_exp env (CatE e1 e2) T -> ok_exp env (CatE e1' e2) T.
Proof. repl (CatE e1 e2). Qed.

Lemma repl_cat2 env e1 e2 e2' T :
  (forall t, ok_exp env e2 t -> ok_exp env e2' t) ->
  ok_exp env (CatE e1 e2) T -> ok_exp env (CatE e1 e2') T.
Proof. repl (CatE e1 e2). Qed.

Lemma repl_acc env e p e' T :
  (forall t, ok_exp env e t -> ok_exp env e' t) ->
  ok_exp env (AccE e p) T -> ok_exp env (AccE e' p) T.
Proof. repl (AccE e p). Qed.

Lemma repl_upd1 env e1 p e2 e1' T :
  (forall t, ok_exp env e1 t -> ok_exp env e1' t) ->
  ok_exp env (UpdE e1 p e2) T -> ok_exp env (UpdE e1' p e2) T.
Proof. repl (UpdE e1 p e2). Qed.

Lemma repl_upd3 env e1 p e2 e2' T :
  (forall t, ok_exp env e2 t -> ok_exp env e2' t) ->
  ok_exp env (UpdE e1 p e2) T -> ok_exp env (UpdE e1 p e2') T.
Proof. repl (UpdE e1 p e2). Qed.

Lemma repl_cvt env e nt1 nt2 e' T :
  (forall t, ok_exp env e t -> ok_exp env e' t) ->
  ok_exp env (CvtE e nt1 nt2) T -> ok_exp env (CvtE e' nt1 nt2) T.
Proof. repl (CvtE e nt1 nt2). Qed.

Lemma repl_sub env e t1 t2 e' T :
  (forall t, ok_exp env e t -> ok_exp env e' t) ->
  ok_exp env (SubE e t1 t2) T -> ok_exp env (SubE e' t1 t2) T.
Proof. repl (SubE e t1 t2). Qed.

Lemma repl_if env e1 e2 e3 e1' T :
  (forall t, ok_exp env e1 t -> ok_exp env e1' t) ->
  ok_exp env (IfE e1 e2 e3) T -> ok_exp env (IfE e1' e2 e3) T.
Proof. repl (IfE e1 e2 e3). Qed.

Lemma repl_opt env e e' T :
  (forall t, ok_exp env e t -> ok_exp env e' t) ->
  ok_exp env (OptE (Some e)) T -> ok_exp env (OptE (Some e')) T.
Proof.
  move=> He H; remember (OptE (Some e)) as E eqn:HE; move: He H.
  intros He H; induction H; try discriminate.
  - case: HE => ?; subst.
    match goal with Ho : option_forall _ _ |- _ => inversion Ho; subst end.
    apply: oke_opt => //; constructor; exact: He.
  - repl_conv.
Qed.

Lemma repl_list env es n e e' T :
  List.nth_error es n = Some e ->
  (forall t, ok_exp env e t -> ok_exp env e' t) ->
  ok_exp env (ListE es) T -> ok_exp env (ListE (update es n e')) T.
Proof.
  move=> Hn He H; remember (ListE es) as E eqn:HE; move: He H.
  intros He H; induction H; try discriminate.
  - case: HE => ?; subst.
    apply: oke_list => //.
    apply Forall_update; first assumption.
    apply: He; exact: (Forall_nth H Hn).
  - repl_conv.
Qed.

Lemma store_iter_body env xs env' :
  vars_only env' -> env_to_store (env @@ many_vars xs @@ env') = env_to_store env.
Proof.
  move=> Hv; have Hm := vars_only_many xs.
  first [ by rewrite !store_app | by rewrite store_app //; exact: vars_only_app ].
Qed.

Lemma repl_iter env e it eps e' T :
  (forall env' t, env_to_store env' = env_to_store env ->
     ok_exp env' e t -> ok_exp env' e' t) ->
  ok_exp env (IterE e it eps) T -> ok_exp env (IterE e' it eps) T.
Proof.
  move=> He H; remember (IterE e it eps) as E eqn:HE; move: He H.
  intros He H; induction H; try discriminate.
  - case: HE => ? ? ?; subst.
    eapply oke_iter; try eassumption.
    apply: He; last eassumption.
    apply: store_iter_body; eapply ok_iter_vars; eassumption.
  - repl_conv.
Qed.

(* Implicit arguments for the constructors used as terms below *)
Arguments oke_conv {env e t t'}.
Arguments oke_list {env es t}.
Arguments oke_opt {env eo t}.
Arguments oke_acc {env e p t t'}.
Arguments oke_upd {env e1 p e2 t1 t2}.
Arguments oke_cat {env e1 e2 t}.
Arguments oke_iter {env env' e it it' eps t}.
Arguments oke_match {env args ps cs t sbst}.
Arguments okpt_conv {env p t t' t''}.
Arguments okpt_the {env p t t'}.
Arguments okpt_idx {env p e t t'}.
Arguments okpt_slice {env p e1 e2 t t'}.
Arguments okpt_dot {env p a x args t t' tfs qs prs}.
Arguments okpt_proj {env p m t t' x args qs prs tcs}.
Arguments opt_some {T P x}.
Arguments opt_none {T P}.

Lemma iter_inv env t1 t2 it : eq_typ (st env) (IterT t1 it) (IterT t2 it) -> eq_typ (st env) t1 t2.
Proof. by case/eq_typ_iter_inv. Qed.

Lemma catable_star env t : catable_typ env (IterT t I_STAR).
Proof. apply: ct_iter; apply: et_plain; exact: rt_refl. Qed.

Lemma step_eq s t t' : step_typ s t (Some t') -> eq_typ s t t'.
Proof. move=> H; exact: (eqt_rule _ _ _ t' (rt_step _ _ _ _ H (rt_refl _ _)) (rt_refl _ _)). Qed.

(* More generation lemmas *)

Lemma gen_str env t fs T :
  ok_exp env (StrE t fs) T ->
  exists tfs, ok_typ env t /\ expand_typ (st env) t (StructT tfs) /\
    List.Forall2 (fun tf f => tf_atom tf = ef_atom f) tfs fs /\
    List.Forall2 (fun tf f => ok_exp env (ef_exp f) (tf_typ tf)) tfs fs /\
    List.Forall (fun f => option_forall (fun qp => ok_quantprems env qp) (ef_qpr f)) fs /\
    eq_typ (st env) T t.
Proof.
  move=> H; remember (StrE t fs) as E eqn:HE; induction H; try discriminate.
  - case: HE => <- <-; exists tfs; do 5 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_inj env t op e q T :
  ok_exp env (CaseE t op e q) T ->
  exists tcs qs' t' prs', ok_typ env t /\ expand_typ (st env) t (VariantT tcs) /\
    List.In (op, qs', t', prs') tcs /\ ok_exp env e t' /\
    option_forall (fun qp => ok_quantprems env qp) q /\ eq_typ (st env) T t.
Proof.
  move=> H; remember (CaseE t op e q) as E eqn:HE; induction H; try discriminate.
  - case: HE => <- <- <- <-; exists tcs, qs', t', prs'; do 5 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_path_slice env p e1 e2 t t' :
  ok_path env (SliceP p e1 e2) t t' ->
  exists t0, ok_path env p t0 (IterT t' I_STAR) /\ ok_exp env e1 (NumT NatT) /\
    ok_exp env e2 (NumT NatT) /\ eq_typ (st env) t t0.
Proof.
  move=> H; remember (SliceP p e1 e2) as P eqn:HP; induction H; try discriminate.
  - case: HP => <- <- <-; exists t; do 3 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_path_dot env p a t t' :
  ok_path env (DotP p a) t t' ->
  exists t0 x args tfs qs prs, ok_path env p t0 (VarT x args) /\
    expand_typ (st env) (VarT x args) (StructT tfs) /\ List.In (a, qs, t', prs) tfs /\
    eq_typ (st env) t t0.
Proof.
  move=> H; remember (DotP p a) as P eqn:HP; induction H; try discriminate.
  - case: HP => <- <-; exists t, x, args, tfs, qs, prs; do 3 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_path_proj env p m t t' :
  ok_path env (UncaseP p m) t t' ->
  exists t0 x args tcs qs prs, ok_path env p t0 (VarT x args) /\
    expand_typ (st env) (VarT x args) (VariantT tcs) /\ List.In (m, qs, t', prs) tcs /\
    eq_typ (st env) t t0.
Proof.
  move=> H; remember (UncaseP p m) as P eqn:HP; induction H; try discriminate.
  - case: HP => <- <-; exists t, x, args, tcs, qs, prs; do 3 (split => //); exact: eq_typ_refl.
  - gen_conv.
Qed.

Lemma gen_var env x T :
  ok_exp env (VarE x) T -> exists t, lookup_exp env x = Some t /\ eq_typ (st env) T t.
Proof.
  move=> H; remember (VarE x) as E eqn:HE; induction H; try discriminate.
  - case: HE => <-; exists t; split => //; exact: eq_typ_refl.
  - gen_conv.
Qed.

(* Inversion of the syntax-directed judgements (no conversion rule) *)

Lemma inv_typ_var env x args :
  ok_typ env (VarT x args) ->
  exists ps insts sb, lookup_typ env x = Some (ps, insts) /\ ok_args env args ps sb.
Proof. move=> H; inversion H; subst; do 3 eexists; split; eassumption. Qed.

Lemma inv_typ_match env x args insts :
  ok_typ env (MatchT x args insts) ->
  exists ps insts' sb, lookup_typ env x = Some (ps, insts') /\ ok_args env args ps sb /\
    List.Forall (fun i => ok_inst env i ps) insts.
Proof. move=> H; inversion H; subst; do 3 eexists; split; [eassumption | split; eassumption]. Qed.

Lemma inv_typ_iter env t it : ok_typ env (IterT t it) -> ok_typ env t /\ (it = I_STAR \/ it = I_OPT).
Proof. move=> H; inversion H; subst; by split. Qed.

Lemma inv_inst env qs args dt ps :
  ok_inst env (qs, args, dt) ps ->
  exists sb, ok_params env qs /\ ok_args (env @@ paramenv qs) args ps sb /\
    ok_deftyp (env @@ paramenv qs) dt.
Proof. move=> H; inversion H; subst; eexists; split; [eassumption | split; eassumption]. Qed.

Lemma inv_deftyp_alias env t : ok_deftyp env (AliasT t) -> ok_typ env t.
Proof. by move=> H; inversion H. Qed.

Lemma inv_iter_sup env x e it X :
  ok_iter env (I_SUP x e) it X ->
  ok_exp env e (NumT NatT) /\ it = I_STAR /\ X = single_var x (NumT NatT).
Proof. move=> H; inversion H; subst; by split. Qed.

Lemma inv_arg_exp env e p sb :
  ok_arg env (ExpA e) p sb -> exists x t, p = ExpP x t /\ sb = subst_svar x e /\ ok_exp env e t.
Proof. move=> H; inversion H; subst; do 2 eexists; split; [reflexivity | split; [reflexivity | eassumption]]. Qed.

Lemma inv_arg_typ env t p sb :
  ok_arg env (TypA t) p sb -> exists x, p = TypP x /\ sb = subst_styp x t /\ ok_typ env t.
Proof. move=> H; inversion H; subst; eexists; split; [reflexivity | split; [reflexivity | eassumption]]. Qed.

Lemma inv_param_exp env x t : ok_param env (ExpP x t) -> ok_typ env t.
Proof. by move=> H; inversion H. Qed.

Lemma inv_prems_one env p X :
  ok_prems env [p] X -> exists X1, ok_prem env p X1 /\ X = X1 @@ env_empty.
Proof.
  move=> H; inversion H as [|? ? ? X1 X2 Hp Hn]; subst.
  inversion Hn; subst; by exists X1.
Qed.

Lemma inv_prem_if env e X : ok_prem env (IfPr e) X -> ok_exp env e BoolT /\ X = env_empty.
Proof. move=> H; inversion H; subst; by split. Qed.

Lemma inv_prem_neg env p X : ok_prem env (NegPr p) X -> ok_prem env p env_empty /\ X = env_empty.
Proof. move=> H; inversion H; subst; by split. Qed.

Lemma inv_prem_let env qs e1 e2 X :
  ok_prem env (LetPr qs e1 e2) X ->
  exists t, ok_exp (env @@ paramenv qs) e1 t /\ ok_exp env e2 t /\ X = paramenv qs.
Proof. move=> H; inversion H; subst; eexists; split; [eassumption | split; [eassumption | reflexivity]]. Qed.

Lemma inv_deftyp_struct env tfs :
  ok_deftyp env (StructT tfs) -> List.Forall (fun tf => ok_typfield env tf) tfs.
Proof. by move=> H; inversion H. Qed.

Lemma inv_deftyp_variant env tcs :
  ok_deftyp env (VariantT tcs) ->
  List.Forall (fun tc => ok_typcase env tc) tcs /\ disjoint (List.map (fun tc => tf_atom tc) tcs).
Proof. move=> H; inversion H; subst; by split. Qed.

Lemma typfield_qp env tf :
  ok_typfield env tf -> ok_quantprems (env @@ tupenv (tf_typ tf)) (tf_quantprems tf).
Proof. case: tf => [[[a qs] t] prs] H; inversion H; subst; econstructor; eassumption. Qed.

Lemma typcase_qp env tc :
  ok_typcase env tc -> ok_quantprems (env @@ tupenv (tf_typ tc)) (tf_quantprems tc).
Proof. case: tc => [[[m qs] t] prs] H; inversion H; subst; econstructor; eassumption. Qed.

Lemma lookup_param_exp env x t : lookup_exp (env @@ paramenv [ExpP x t]) x = Some t.
Proof. rewrite /lookup_exp /=; apply: StringMap.find_1; apply: StringMap.add_1; reflexivity. Qed.

Lemma vars_only_param_exp x t : vars_only (paramenv [ExpP x t]).
Proof. by []. Qed.

(* Lists *)

Lemma Forall2_nth_r A B (P : A -> B -> Prop) l1 l2 n y :
  List.Forall2 P l1 l2 -> List.nth_error l2 n = Some y ->
  exists x, List.nth_error l1 n = Some x /\ P x y.
Proof.
  move=> H; elim: H n => [|a b l1' l2' Hab _ IH] [|n] //= Hn.
  - case: Hn => <-; by exists a.
  - exact: IH.
Qed.

Lemma Forall2_update_r A B (P : A -> B -> Prop) l1 l2 n y y' :
  List.Forall2 P l1 l2 -> List.nth_error l2 n = Some y ->
  (forall x, List.nth_error l1 n = Some x -> P x y -> P x y') ->
  List.Forall2 P l1 (update l2 n y').
Proof.
  rewrite /update => H; elim: H n => [|a b l1' l2' Hab Hl IH] [|n] //= Hn Hy.
  - case: Hn => Hb; subst b; constructor => //; exact: Hy _ erefl Hab.
  - constructor => //; exact: IH n Hn (fun x Hx => Hy x Hx).
Qed.

Lemma Forall_nth_seq A (P : A -> Prop) l d i :
  List.Forall P l -> i < size l -> P (nth d l i).
Proof.
  elim: l i => [|a l IH] i H Hi; first by rewrite ltn0 in Hi.
  inversion H; subst; case: i Hi => [|i] Hi //=; exact: IH.
Qed.

Lemma Forall_iota (P : nat -> Prop) a n :
  (forall i, a <= i -> i < a + n -> P i) -> List.Forall P (iota a n).
Proof.
  elim: n a => [|n IH] a H /=; first by constructor.
  constructor; first by apply: H; [exact: leqnn | rewrite addnS ltnS leq_addr].
  apply: IH => i Hi Hi'; apply: H; [exact: ltnW | by rewrite addnS -addSn].
Qed.

Lemma in_map_In (A : eqType) B (f : B -> A) l y : List.In y l -> f y \in List.map f l.
Proof.
  elim: l => //= b l IH [->|H]; rewrite in_cons; first by rewrite eqxx.
  by rewrite IH ?orbT.
Qed.

(* Distinct atoms: an atom names at most one field or case *)
Lemma disjoint_In (A : eqType) B (f : B -> A) l x y :
  disjoint (List.map f l) -> List.In x l -> List.In y l -> f x = f y -> x = y.
Proof.
  elim: l => //= a l IH /andP [Hn Hd] [<-|Hx] [<-|Hy] Hf //.
  - by rewrite Hf (in_map_In f Hy) in Hn.
  - by rewrite -Hf (in_map_In f Hx) in Hn.
  - exact: IH.
Qed.


(* THE SUBSTITUTION LEMMA

   Typing is stable under a well-typed substitution.  It is stated in the
   instances the step rules use; in each, the types outside the scope of
   the instantiated variables (the clause type t, the parameters ps, the
   body type of an iteration) stay as they are.  That relies on the
   variable convention: the instantiated names do not occur in those
   types.  The IL does not enforce it (MATCH quantifiers and pulled
   variables may shadow the environment, and refreshing goes through the
   abstract Fresh_id), so the instances are admitted.  A proof would be a
   mutual induction over the typing judgements, with weakening, renaming
   (for the refreshed binders) and eq_typ under substitution, which in
   turn needs substitutivity of step_typ.

   The substitution functions rename every SUP index and MATCH quantifier,
   even under subst_empty, and eq_typ only relates types with a common
   reduct, so a stuck type is not equivalent to its renamed copy.  The
   instances that substitute into types therefore also need typing to be
   closed under renaming of bound names, which no rule provides. *)

(* Instantiating the quantifiers of a clause (Ok_subst, as in MATCH-guess) *)
Lemma subst_clause E qs args e prs ps t sbst :
  ok_clause E (qs, args, e, prs) ps t -> ok_subst E sbst qs ->
  ok_clause E ([], List.map (subst_arg sbst) args,
               (subst_expprems sbst e prs).1, (subst_expprems sbst e prs).2) ps t.
Admitted.

(* Instantiating the quantifiers of quantified premises after refreshing
   their binders (QUANTPREMS-guess) *)
Lemma subst_quantprems_inst E qs prs sbst av prs' s' :
  ok_quantprems E (qs, prs) -> ok_subst E sbst qs -> refresh_prems av prs = (prs', s') ->
  ok_quantprems E ([], List.map (subst_prem sbst) prs').
Admitted.

(* Instantiating the tuple binders of a field or case type by the
   projections of a value of that type ($tupsubst) *)
Lemma subst_tupsubst E e t qp :
  ok_exp E e t -> ok_quantprems (E @@ tupenv t) qp ->
  ok_quantprems E (subst_quantprems (tupsubst e t) qp).
Admitted.

(* Instantiating the pulled variables of an iteration body *)
Lemma subst_pulls E xts es e t :
  List.Forall2 (fun xt e' => ok_exp E e' xt.2) xts es ->
  ok_exp (E @@ many_vars xts) e t -> ok_typ E t ->
  ok_exp E (subst_exp (many_svars (zip (List.map fst xts) es)) e) t.
Admitted.

(* The same, with the index variable of ITER-SUP instantiated as well *)
Lemma subst_pulls_idx E xts es y i e t :
  List.Forall2 (fun xt e' => ok_exp E e' xt.2) xts es ->
  ok_exp (E @@ many_vars xts @@ single_var y (NumT NatT)) e t -> ok_typ E t ->
  ok_exp E (subst_exp (append_subst (many_svars (zip (List.map fst xts) es))
                                    (subst_svar y (NumE (NatE (N.of_nat i))))) e) t.
Admitted.

(* A single quantifier, instantiated by the argument that matches it *)
Lemma ok_subst_one E q a sbst sb :
  arg_for_param a q = Some sbst -> ok_arg E a q sb -> ok_subst E sbst [q].
Admitted.

(* Weakening: a substitution typed in the store is typed in any environment
   over that store (again under the variable convention) *)
Lemma ok_subst_weaken env X sbst qs :
  ok_subst (store_to_env (env_to_store env)) sbst qs -> ok_subst (env @@ X) sbst qs.
Admitted.

(* Needs confluence and the inversion described at expand_typ_step: a type
   expands to at most one structure or variant definition. *)
Lemma expand_typ_det s t dt1 dt2 :
  expand_typ s t dt1 -> expand_typ s t dt2 ->
  (forall t0, dt1 <> AliasT t0) -> (forall t0, dt2 <> AliasT t0) -> dt1 = dt2.
Admitted.

(* Consequences used by the cases *)

Lemma pull_opts env eps es :
  List.Forall (fun ep => ok_exp env (pull_exp ep) (IterT (pull_typ ep) I_OPT)) eps ->
  List.Forall2 (fun ep e' => pull_exp ep = OptE (Some e')) eps es ->
  List.Forall2 (fun xt e' => ok_exp env e' xt.2)
    (List.map (fun ep => (pull_id ep, pull_typ ep)) eps) es.
Proof.
  move=> Hps Hf; elim: Hf Hps => [|ep e1 eps' es' He1 _ IH] Hps /=; first by constructor.
  inversion Hps as [|? ? Hep Hps']; subst.
  constructor; last exact: IH.
  rewrite He1 in Hep.
  have [t1 [Hso [_ Heq]]] := gen_opt Hep.
  inversion Hso as [|? He]; subst.
  exact: conv He (eq_typ_sym (iter_inv Heq)).
Qed.

Lemma pull_rows env eps ess n i d :
  List.Forall (fun ep => ok_exp env (pull_exp ep) (IterT (pull_typ ep) I_STAR)) eps ->
  List.Forall2 (fun ep es => pull_exp ep = ListE es) eps ess ->
  List.Forall (fun es => size es = n) ess -> i < n ->
  List.Forall2 (fun xt e' => ok_exp env e' xt.2)
    (List.map (fun ep => (pull_id ep, pull_typ ep)) eps) (List.map (fun es => nth d es i) ess).
Proof.
  move=> Hps Hf Hn Hi; elim: Hf Hps Hn => [|ep es eps' ess' He1 _ IH] Hps Hn /=; first by constructor.
  inversion Hps as [|? ? Hep Hps']; inversion Hn as [|? ? Hsz Hn']; subst.
  constructor; last exact: IH.
  rewrite He1 in Hep.
  have [t1 [Hfe [_ Heq]]] := gen_list Hep.
  apply: conv _ (eq_typ_sym (iter_inv Heq)).
  exact: Forall_nth_seq Hfe Hi.
Qed.

Lemma str_fields env tfs fs :
  List.Forall2 (fun tf f => tf_atom tf = ef_atom f) tfs fs ->
  List.Forall2 (fun tf f => ok_exp env (ef_exp f) (tf_typ tf)) tfs fs ->
  List.Forall (fun tf => ok_typfield env tf) tfs ->
  List.Forall2 (fun tf f => tf_atom tf = ef_atom f) tfs
    (list_zipWith (fun f tf => (ef_atom f, ef_exp f,
       Some (subst_quantprems (tupsubst (ef_exp f) (tf_typ tf)) (tf_quantprems tf)))) fs tfs) /\
  List.Forall2 (fun tf f => ok_exp env (ef_exp f) (tf_typ tf)) tfs
    (list_zipWith (fun f tf => (ef_atom f, ef_exp f,
       Some (subst_quantprems (tupsubst (ef_exp f) (tf_typ tf)) (tf_quantprems tf)))) fs tfs) /\
  List.Forall (fun f => option_forall (fun qp => ok_quantprems env qp) (ef_qpr f))
    (list_zipWith (fun f tf => (ef_atom f, ef_exp f,
       Some (subst_quantprems (tupsubst (ef_exp f) (tf_typ tf)) (tf_quantprems tf)))) fs tfs).
Proof.
  move=> Ha; elim: Ha => [|tf f tfs' fs' Hat _ IH] Hf Htf; first by rewrite /list_zipWith.
  inversion Hf as [|? ? ? ? Hte Hf']; inversion Htf as [|? ? Htf1 Htf']; subst.
  have [Ha' [Hf'' Hq']] := IH Hf' Htf'.
  rewrite /list_zipWith /= -/(list_zipWith _ fs' tfs').
  split; first by constructor.
  split; first by constructor.
  constructor => //; apply: opt_some; exact: subst_tupsubst Hte (typfield_qp Htf1).
Qed.

(* The invariants *)

(* The definitions of the store are well typed, in every environment over it *)
Definition ok_store (s : store) : Prop :=
  forall env, env_to_store env = s ->
  (forall x ps insts, lookup_typ env x = Some (ps, insts) ->
     List.Forall (fun i => ok_inst env i ps) insts) /\
  (forall x ps t cs, lookup_fun env x = Some (ps, t, cs) ->
     ok_params env ps /\ List.Forall (fun c => ok_clause (env @@ paramenv ps) c ps t) cs) /\
  (forall x ps t rules, lookup_rel env x = Some (ps, t, rules) ->
     ok_params env ps /\ List.Forall (fun r => ok_rule (env @@ paramenv ps) r t) rules).

(* The premises of Ok_exp/ITER for one pulled variable *)
Definition ok_pull (env : il_env) (it : iter) (ep : exppull) : Prop :=
  ok_typ env (pull_typ ep) /\ ok_exp env (pull_exp ep) (IterT (pull_typ ep) it).

(* The premises of Ok_prem/ITER for one pushed variable, Ein being the
   environment of the iterated premise *)
Definition ok_push (env Ein : il_env) (it : iter) (pu : exppush) (t2 : il_typ) : Prop :=
  ok_typ env (push_typ pu) /\ eq_typ (env_to_store env) (push_typ pu) (IterT t2 it) /\
  ok_exp Ein (push_exp pu) t2.

Definition ok_expfield (env : il_env) (f : expfield) (t : il_typ) : Prop :=
  ok_exp env (ef_exp f) t /\ option_forall (fun qp => ok_quantprems env qp) (ef_qpr f).

(* A match pair: the value side is typed in env, the pattern side in env
   extended by the quantifiers still to be instantiated, at the same type *)
Definition ok_expmatch (env : il_env) (qs : list il_quant) (em : expmatch) : Prop :=
  exists t, ok_exp env em.1 t /\ ok_exp (env @@ paramenv qs) em.2 t.

Definition ok_argmatch (env : il_env) (qs : list il_quant) (am : argmatch) : Prop :=
  exists p sb1 sb2, ok_arg env am.1 p sb1 /\ ok_arg (env @@ paramenv qs) am.2 p sb2.

(* sbst replaces each variable bound in X by an expression of its type *)
Definition ok_bindsubst (env : il_env) (sbst : il_subst) (X : il_env) : Prop :=
  forall x t, lookup_exp X x = Some t ->
    ok_exp env (subst_exp sbst (VarE x)) (subst_typ sbst t).

(* Admitted auxiliary lemmas *)

(* Needs: the empty substitution is the identity on expressions and types,
   and lookup in the right-biased union env @@ X finds X's bindings. *)
Lemma ok_bindsubst_empty env X : ok_bindsubst (env @@ X) subst_empty X.
Admitted.

(* Needs: the identity substitution is well typed; each quantifier, as an
   argument, is typed by itself in env @@ paramenv qs (by induction on qs,
   with weakening for the later quantifiers). *)
Lemma ok_subst_empty env qs : ok_params env qs -> ok_subst (env @@ paramenv qs) subst_empty qs.
Admitted.

(* Needs confluence and an inversion of reduce_typ from the expanded form:
   MATCH x eps ((eps, eps, dt) :: inst* ) only reduces inside inst*, since
   Step_argmatch has no rule for an empty match and dt is not stepped. *)
Lemma expand_typ_step s t t' dt :
  step_typ s t (Some t') -> expand_typ s t dt -> (forall t0, dt <> AliasT t0) ->
  expand_typ s t' dt.
Admitted.

(* PRESERVATION: one statement per step relation, for a step that does not
   fail, in any environment over the store of the step; and regularity of
   type reduction and expansion (pres_reduce, pres_expand), which the rules
   with an expand_typ premise use.

   The proof is one case per rule, generated in rule order.  It uses braces
   rather than bullets: in a mutual Fixpoint proof bullets do not focus.
   Every recursive call is on a premise of the rule (Guarded. succeeds
   before Admitted). *)

Fixpoint pres_typ s t ot (H : step_typ s t ot) {struct H} :
  ok_store s -> forall env t', env_to_store env = s -> ot = Some t' ->
  ok_typ env t -> ok_typ env t'
with pres_iter s it oit (H : step_iter s it oit) {struct H} :
  ok_store s -> forall env it' it2 X, env_to_store env = s -> oit = Some it' ->
  ok_iter env it it2 X -> ok_iter env it' it2 X
with pres_exppull s ep oep (H : step_exppull s ep oep) {struct H} :
  ok_store s -> forall env ep' it, env_to_store env = s -> oep = Some ep' ->
  ok_pull env it ep ->
  pull_id ep' = pull_id ep /\ eq_typ s (pull_typ ep) (pull_typ ep') /\ ok_pull env it ep'
with pres_exppush s pu opu (H : step_exppush s pu opu) {struct H} :
  ok_store s -> forall env Ein pu' it t2,
  env_to_store env = s -> env_to_store Ein = s -> opu = Some pu' ->
  ok_push env Ein it pu t2 ->
  push_id pu' = push_id pu /\ eq_typ s (push_typ pu) (push_typ pu') /\ ok_push env Ein it pu' t2
with pres_exp s e oe (H : step_exp s e oe) {struct H} :
  ok_store s -> forall env e' t, env_to_store env = s -> oe = Some e' ->
  ok_exp env e t -> ok_exp env e' t
with pres_expfield s f ofd (H : step_expfield s f ofd) {struct H} :
  ok_store s -> forall env f' t, env_to_store env = s -> ofd = Some f' ->
  ef_atom f' = ef_atom f /\ (ok_expfield env f t -> ok_expfield env f' t)
with pres_path s p op (H : step_path s p op) {struct H} :
  ok_store s -> forall env p' t t', env_to_store env = s -> op = Some p' ->
  ok_path env p t t' -> ok_path env p' t t'
with pres_argmatch s qs ams sbst oqa (H : step_argmatch s qs ams sbst oqa) {struct H} :
  ok_store s -> forall env qs' ams', env_to_store env = s -> oqa = Some (qs', ams') ->
  ok_params env qs -> List.Forall (ok_argmatch env qs) ams ->
  ok_params env qs' /\ List.Forall (ok_argmatch env qs') ams' /\
  ok_subst (env @@ paramenv qs') sbst qs
with pres_argmatch_plain s ams oams (H : step_argmatch_plain s ams oams) {struct H} :
  ok_store s -> forall env qs ams', env_to_store env = s -> oams = Some ams' ->
  List.Forall (ok_argmatch env qs) ams -> List.Forall (ok_argmatch env qs) ams'
with pres_expmatch s qs ems sbst oqe (H : step_expmatch s qs ems sbst oqe) {struct H} :
  ok_store s -> forall env qs' ems', env_to_store env = s -> oqe = Some (qs', ems') ->
  ok_params env qs -> List.Forall (ok_expmatch env qs) ems ->
  ok_params env qs' /\ List.Forall (ok_expmatch env qs') ems' /\
  ok_subst (env @@ paramenv qs') sbst qs
with pres_expmatch_plain s ems oems (H : step_expmatch_plain s ems oems) {struct H} :
  ok_store s -> forall env qs ems', env_to_store env = s -> oems = Some ems' ->
  List.Forall (ok_expmatch env qs) ems -> List.Forall (ok_expmatch env qs) ems'
with pres_arg s a oa (H : step_arg s a oa) {struct H} :
  ok_store s -> forall env a' p sb, env_to_store env = s -> oa = Some a' ->
  ok_arg env a p sb -> exists sb', ok_arg env a' p sb'
with pres_param s p op (H : step_param s p op) {struct H} :
  ok_store s -> forall env p', env_to_store env = s -> op = Some p' ->
  ok_param env p -> ok_param env p'
with pres_prems s prs sbst ops (H : step_prems s prs sbst ops) {struct H} :
  ok_store s -> forall env prs' X, env_to_store env = s -> ops = Some prs' ->
  ok_prems env prs X ->
  exists X', ok_prems env prs' X' /\ ok_bindsubst (env @@ X') sbst X
with pres_quantprems s qp oqp (H : step_quantprems s qp oqp) {struct H} :
  ok_store s -> forall env qp', env_to_store env = s -> oqp = Some qp' ->
  ok_quantprems env qp -> ok_quantprems env qp'
with pres_inst s i oi (H : step_inst s i oi) {struct H} :
  ok_store s -> forall env i' ps, env_to_store env = s -> oi = Some i' ->
  ok_inst env i ps -> ok_inst env i' ps
with pres_clause s c oc (H : step_clause s c oc) {struct H} :
  ok_store s -> forall env c' ps t, env_to_store env = s -> oc = Some c' ->
  ok_clause env c ps t -> ok_clause env c' ps t
with pres_reduce s t ot (H : reduce_typ s t ot) {struct H} :
  ok_store s -> forall env t', env_to_store env = s -> ot = Some t' ->
  ok_typ env t -> ok_typ env t'
with pres_expand s t dt (H : expand_typ s t dt) {struct H} :
  ok_store s -> forall env, env_to_store env = s -> ok_typ env t -> ok_deftyp env dt.
Proof.
  { (* step_typ *)
    case: H => {s t ot}.
    { (* stt_var_apply *)
      move=> s x args ps insts Hl _ Hs env t' Hst [<-] Ht; subst s.
      have [ps0 [insts0 [sb [Hl0 Ha]]]] := inv_typ_var Ht.
      have Hl' : lookup_typ env x = Some (ps, insts) by exact: Hl.
      rewrite Hl' in Hl0; case: Hl0 => ? ?; subst ps0 insts0.
      have [Hi _] := Hs env erefl.
      eapply okt_match; [exact: Hl' | exact: Ha | exact: Hi Hl']. }
    { (* stt_match_alias *)
      move=> s x t insts Hs env t' Hst [<-] Ht.
      have [ps [insts' [sb [_ [_ Hi]]]]] := inv_typ_match Ht.
      inversion Hi as [|? ? Hi1 _]; subst.
      have [sb' [_ [_ Hd]]] := inv_inst Hi1.
      rewrite paramenv_nil append_env_empty_r in Hd.
      exact: inv_deftyp_alias Hd. }
    { (* stt_match_match *)
      (* MATCHINV: the per-pair ok_argmatch forgets how later parameters depend
         on earlier ones; needs a list-level invariant (ok_args on both sides)
         before subst_clause applies. *)
      admit. }
    { (* stt_match_fail *)
      move=> s x args qs args' dt insts sbst _ _ Hs env t' Hst [<-] Ht.
      have [ps [insts' [sb [Hl [Ha Hi]]]]] := inv_typ_match Ht.
      inversion Hi; subst; eapply okt_match; eassumption. }
    { (* stt_var_ctx *)
      (* ARGS *)
      admit. }
    { (* stt_match_ctx1 *)
      (* ARGS *)
      admit. }
    { (* stt_match_ctx2 *)
      move=> s x args insts n i oi Hn H0 Hs env t' Hst Ho Ht; case: oi H0 Ho => [i'|] H0 //= [<-]; subst s.
      have [ps [insts' [sb [Hl [Ha Hi]]]]] := inv_typ_match Ht.
      eapply okt_match; [exact: Hl | exact: Ha |].
      apply Forall_update; first exact: Hi.
      exact: pres_inst _ _ _ H0 Hs env i' ps erefl erefl (Forall_nth Hi Hn). }
    { (* stt_tup_ctx *)
      (* DEPTUP and CONV: the later components are checked with x bound to t. *)
      admit. }
    { (* stt_iter_ctx *)
      move=> s t it ot H0 Hs env t'' Hst Ho Ht; case: ot H0 Ho => [t'|] H0 //= [<-]; subst s.
      have [Ht0 Hit] := inv_typ_iter Ht.
      eapply okt_iter; [exact: pres_typ _ _ _ H0 Hs env t' erefl erefl Ht0 | exact: Hit]. }
  }
  { (* step_iter *)
    case: H => {s it oit}.
    { (* si_sup_ctx *)
      move=> s x e oe H0 Hs env it' it2 X Hst Ho Hi; case: oe H0 Ho => [e'|] H0 //= [<-]; subst s.
      have [He [-> ->]] := inv_iter_sup Hi.
      apply: oki_sup; exact: pres_exp _ _ _ H0 Hs env e' _ erefl erefl He. }
  }
  { (* step_exppull *)
    case: H => {s ep oep}.
    { (* sepl_ctx1 *)
      move=> s x t e ot H0 Hs env ep' it Hst Ho [Ht He]; case: ot H0 Ho => [t'|] H0 //= [<-]; subst s.
      rewrite /ok_pull /pull_id /pull_typ /pull_exp /= in Ht He *.
      have Heq := step_eq H0.
      split => //; split => //; split; first exact: pres_typ _ _ _ H0 Hs env t' erefl erefl Ht.
      exact: conv He (eq_typ_iter _ Heq). }
    { (* sepl_ctx2 *)
      move=> s x t e oe H0 Hs env ep' it Hst Ho [Ht He]; case: oe H0 Ho => [e'|] H0 //= [<-]; subst s.
      rewrite /ok_pull /pull_id /pull_typ /pull_exp /= in Ht He *.
      split => //; split; first exact: eq_typ_refl.
      split => //; exact: pres_exp _ _ _ H0 Hs env e' _ erefl erefl He. }
  }
  { (* step_exppush *)
    case: H => {s pu opu}.
    { (* seps_ctx1 *)
      move=> s e x t oe H0 Hs env Ein pu' it t2 Hst HstI Ho [Ht [Heq He]]; case: oe H0 Ho => [e'|] H0 //= [<-]; subst s.
      rewrite /ok_push /push_id /push_typ /push_exp /= in Ht Heq He *.
      split => //; split; first exact: eq_typ_refl.
      do 2 (split => //); exact: pres_exp _ _ _ H0 Hs Ein e' _ HstI erefl He. }
    { (* seps_ctx2 *)
      move=> s e x t ot H0 Hs env Ein pu' it t2 Hst HstI Ho [Ht [Heq He]]; case: ot H0 Ho => [t'|] H0 //= [<-]; subst s.
      rewrite /ok_push /push_id /push_typ /push_exp /= in Ht Heq He *.
      have Heq' := step_eq H0.
      split => //; split => //; split; first exact: pres_typ _ _ _ H0 Hs env t' erefl erefl Ht.
      split => //; exact: eq_typ_trans (eq_typ_sym Heq') Heq. }
  }
  { (* step_exp *)
    case: H => {s e oe}.
    { (* se_un_bool *)
      move=> s op b Hs env e' T Hst [<-] H; exact: oke_conv (oke_bool _ _) (gen_un_bool H). }
    { (* se_un_num *)
      move=> s op n n' Hn Hs env e' T Hst [<-] H.
      have [nt [nt' [He [Hop Heq]]]] := gen_un_num H.
      have Hnt := eq_typ_num (gen_num He); subst nt.
      rewrite -(numun_typ Hn Hop) in Heq; exact: oke_conv (ok_num env n') Heq. }
    { (* se_bin_bool *)
      move=> s op b1 b2 Hs env e' T Hst [<-] H; exact: oke_conv (oke_bool _ _) (gen_bin_bool H). }
    { (* se_bin_num *)
      move=> s op n1 n2 n3 Hb Hs env e' T Hst [<-] H.
      have [nt1 [nt2 [nt [He1 [He2 [Hop Heq]]]]]] := gen_bin_num H.
      have Hnt1 := eq_typ_num (gen_num He1); have Hnt2 := eq_typ_num (gen_num He2); subst nt1 nt2.
      case: op Hb Hop H => Hb Hop _.
      (* SUB and DIV: FALSE, see sub_counterexample *)
      2, 4: admit.
      all: rewrite -(numbin_typ _ _ Hb Hop) in Heq; [exact: oke_conv (ok_num env n3) Heq | discriminate | discriminate]. }
    { (* se_cmp_eq_true *)
      move=> s v1 v2 _ Hs env e' T Hst [<-] H; exact: oke_conv (oke_bool _ _) (gen_cmp H). }
    { (* se_cmp_eq_false *)
      move=> s v1 v2 _ Hs env e' T Hst [<-] H; exact: oke_conv (oke_bool _ _) (gen_cmp H). }
    { (* se_cmp_ne_true *)
      move=> s v1 v2 _ Hs env e' T Hst [<-] H; exact: oke_conv (oke_bool _ _) (gen_cmp H). }
    { (* se_cmp_ne_false *)
      move=> s v1 v2 _ Hs env e' T Hst [<-] H; exact: oke_conv (oke_bool _ _) (gen_cmp H). }
    { (* se_cmp_num *)
      move=> s op n1 n2 b _ Hs env e' T Hst [<-] H; exact: oke_conv (oke_bool _ _) (gen_cmp H). }
    { (* se_lift_none *)
      move=> s Hs env e' T Hst [<-] H.
      have [t0 [Ho Heq]] := gen_lift H.
      have [t1 [_ [Ht1 Heq1]]] := gen_opt Ho.
      apply: oke_conv (oke_list (List.Forall_nil _) Ht1) _.
      exact: eq_typ_trans Heq (eq_typ_iter _ (iter_inv Heq1)). }
    { (* se_lift_some *)
      move=> s e Hs env e' T Hst [<-] H.
      have [t0 [Ho Heq]] := gen_lift H.
      have [t1 [Hso [Ht1 Heq1]]] := gen_opt Ho.
      inversion Hso as [|? He]; subst.
      apply: oke_conv (oke_list (List.Forall_cons _ He (List.Forall_nil _)) Ht1) _.
      exact: eq_typ_trans Heq (eq_typ_iter _ (iter_inv Heq1)). }
    { (* se_sel_tup *)
      (* DEPTUP: the type of a projection substitutes the earlier projections. *)
      admit. }
    { (* se_len_list *)
      move=> s vs Hs env e' T Hst [<-] H; exact: oke_conv (oke_nat _ _) (gen_len H). }
    { (* se_mem_true *)
      move=> s v vs _ Hs env e' T Hst [<-] H; exact: oke_conv (oke_bool _ _) (gen_mem H). }
    { (* se_mem_false *)
      move=> s v vs _ Hs env e' T Hst [<-] H; exact: oke_conv (oke_bool _ _) (gen_mem H). }
    { (* se_cat_opt1 *)
      move=> s eo Hs env e' T Hst [<-] H.
      have [t0 [H1 [_ Heq]]] := gen_cat H; exact: oke_conv H1 Heq. }
    { (* se_cat_opt2 *)
      move=> s eo Hs env e' T Hst [<-] H.
      have [t0 [_ [H2 Heq]]] := gen_cat H; exact: oke_conv H2 Heq. }
    { (* se_cat_opt_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* se_cat_list *)
      move=> s es1 es2 Hs env e' T Hst [<-] H.
      have [t0 [H1 [H2 Heq]]] := gen_cat H.
      have [t1 [Hf1 [Ht1 Heq1]]] := gen_list H1.
      have [t2 [Hf2 [_ Heq2]]] := gen_list H2.
      have H12 := iter_inv (eq_typ_trans (eq_typ_sym Heq1) Heq2).
      apply: oke_conv (oke_list _ Ht1) (eq_typ_trans Heq Heq1).
      apply List.Forall_app; split => //.
      apply: List.Forall_impl Hf2 => e2 He2; exact: conv He2 (eq_typ_sym H12). }
    { (* se_cat_str *)
      (* FIELDS: the fields of both records must match the expanded definition. *)
      admit. }
    { (* se_str *)
      move=> s t fs tfs H1 _ _ Hs env e' T Hst [<-] H; subst s.
      have [tfs0 [Ht [He [Ha [Hf [_ Heq]]]]]] := gen_str H.
      have Hd : StructT tfs0 = StructT tfs.
      { apply: (expand_typ_det He H1); move=> t0 Hc; discriminate. }
      case: Hd => Hd; subst tfs0.
      have Htf := inv_deftyp_struct (pres_expand _ _ _ H1 Hs env erefl Ht).
      have [Ha' [Hf' Hq']] := str_fields Ha Hf Htf.
      apply: oke_conv _ Heq; eapply oke_str; [exact Ht | exact He | exact Ha' | exact Hf' | exact Hq']. }
    { (* se_inj *)
      move=> s t op e tcs qs t' prs H1 Hin Hs env e'' T Hst [<-] H; subst s.
      have [tcs0 [qs0 [t0 [prs0 [Ht [He [Hin0 [He0 [_ Heq]]]]]]]]] := gen_inj H.
      have Hd : VariantT tcs0 = VariantT tcs.
      { apply: (expand_typ_det He H1); move=> t1 Hc; discriminate. }
      case: Hd => Hd; subst tcs0.
      have [Hok Hdj] := inv_deftyp_variant (pres_expand _ _ _ H1 Hs env erefl Ht).
      have Htc := proj1 (List.Forall_forall _ _) Hok _ Hin0.
      (* the atoms of a variant are distinct, so op names a single case *)
      have Hc := disjoint_In Hdj Hin0 Hin erefl.
      inversion Hc; subst.
      apply: oke_conv _ Heq; eapply oke_inj; [exact Ht | exact He | exact Hin0 | exact He0 | ].
      apply: opt_some; exact: subst_tupsubst He0 (typcase_qp Htc). }
    { (* se_acc_root *)
      move=> s e Hs env e' T Hst [<-] H.
      have [t0 [t1 [He [Hp Heq]]]] := gen_acc H.
      exact: oke_conv He (eq_typ_trans Heq (eq_typ_sym (gen_path_root Hp))). }
    { (* se_acc_the_some *)
      move=> s e p e' H0 Hs env e'' T Hst [<-] H; subst s.
      have [t0 [t1 [He [Hp Heq]]]] := gen_acc H.
      have [t2 [Hp' Heq2]] := gen_path_the Hp.
      have [t3 [Hso [_ Heq3]]] := gen_opt (pres_exp _ _ _ H0 Hs env _ _ erefl erefl (oke_acc (conv He Heq2) Hp')).
      inversion Hso as [|? He']; subst.
      exact: oke_conv He' (eq_typ_trans Heq (iter_inv Heq3)). }
    { (* se_acc_the_none: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* se_acc_idx_inb *)
      move=> s e p vs n v H0 Hn Hs env e' T Hst [<-] H; subst s.
      have [t0 [t1 [He [Hp Heq]]]] := gen_acc H.
      have [t2 [Hp' [_ Heq2]]] := gen_path_idx Hp.
      have [t3 [Hf [_ Heq3]]] := gen_list (pres_exp _ _ _ H0 Hs env _ _ erefl erefl (oke_acc (conv He Heq2) Hp')).
      have Hv := Forall_nth Hf (List.map_nth_error val_to_exp _ _ Hn).
      exact: oke_conv Hv (eq_typ_trans Heq (iter_inv Heq3)). }
    { (* se_acc_idx_oob: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* se_acc_slice_inb *)
      (* FALSE: Ok_path/SLICE gives the slice the element type, the result is a list. *)
      admit. }
    { (* se_acc_slice_oob: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* se_acc_dot *)
      (* FIELDS *)
      admit. }
    { (* se_acc_proj_good *)
      (* FIELDS *)
      admit. }
    { (* se_acc_proj_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* se_upd_root *)
      move=> s v1 e2 Hs env e' T Hst [<-] H.
      have [t1 [t2 [_ [He2 [Hp Heq]]]]] := gen_upd H.
      exact: oke_conv He2 (eq_typ_trans Heq (gen_path_root Hp)). }
    { (* se_upd_the_some *)
      move=> s e1 p e2 v' H0 Hs env e' T Hst [<-] H; subst s.
      have [t1 [t2 [He1 [He2 [Hp Heq]]]]] := gen_upd H.
      have [t0 [Hp' Heq0]] := gen_path_the Hp.
      have He1' := conv He1 Heq0.
      have [t3 [_ [Ht3 Heq3]]] := gen_opt (pres_exp _ _ _ H0 Hs env _ _ erefl erefl (oke_acc He1' Hp')).
      have H23 := iter_inv Heq3.
      have Ho := oke_opt (opt_some (conv He2 H23)) Ht3.
      have Ho' := conv Ho (eq_typ_iter _ (eq_typ_sym H23)).
      exact: oke_conv (oke_upd He1' Ho' Hp') (eq_typ_trans Heq Heq0). }
    { (* se_upd_the_none: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* se_upd_idx_inb *)
      move=> s e1 p n e2 vs H0 _ Hs env e' T Hst [<-] H; subst s.
      have [t1 [t2 [He1 [He2 [Hp Heq]]]]] := gen_upd H.
      have [t0 [Hp' [_ Heq0]]] := gen_path_idx Hp.
      have He1' := conv He1 Heq0.
      have [t3 [Hf [Ht3 Heq3]]] := gen_list (pres_exp _ _ _ H0 Hs env _ _ erefl erefl (oke_acc He1' Hp')).
      have H23 := iter_inv Heq3.
      have Hl := oke_list (Forall_update n Hf (conv He2 H23)) Ht3.
      have Hl' := conv Hl (eq_typ_iter _ (eq_typ_sym H23)).
      exact: oke_conv (oke_upd He1' Hl' Hp') (eq_typ_trans Heq Heq0). }
    { (* se_upd_idx_oob: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* se_upd_slice_inb *)
      (* FALSE: as se_acc_slice_inb. *)
      admit. }
    { (* se_upd_slice_oob: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* se_upd_dot *)
      (* FIELDS *)
      admit. }
    { (* se_upd_proj_good *)
      (* FIELDS *)
      admit. }
    { (* se_upd_proj_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* se_ext *)
      move=> s e1 p e2 Hs env e' T Hst [<-] H.
      have [t1 [t2 [He1 [He2 [Hp Heq]]]]] := gen_ext H.
      have Hc := oke_cat (oke_acc He1 Hp) He2 (catable_star env t2).
      exact: oke_conv (oke_upd He1 Hc Hp) Heq. }
    { (* se_iter_quest_none *)
      move=> s e eps _ Hs env e' T Hst [<-] H.
      have [X [it' [t0 [Hi [_ [_ [_ [Ht0 Heq]]]]]]]] := gen_iter H.
      inversion Hi; subst.
      exact: oke_conv (oke_opt opt_none Ht0) Heq. }
    { (* se_iter_quest_some *)
      move=> s e eps es _ Hf Hs env e' T Hst [<-] H.
      have [X [it' [t0 [Hi [_ [Hps [He [Ht0 Heq]]]]]]]] := gen_iter H.
      inversion Hi; subst.
      rewrite append_env_empty_r in He.
      have Hb := subst_pulls (pull_opts Hps Hf) He Ht0.
      rewrite List.map_map in Hb.
      exact: oke_conv (oke_opt (opt_some Hb) Ht0) Heq. }
    { (* se_iter_plus *)
      move=> s e eps ess es0 ess' _ _ _ Hs env e' T Hst [<-] H.
      have [X [it' [t0 [Hi [Ht [Hps [He [Ht0 Heq]]]]]]]] := gen_iter H.
      inversion Hi; subst.
      exact: oke_conv (oke_iter (oki_star _) Ht Hps He Ht0) Heq. }
    { (* se_iter_star *)
      (* WEAKEN: the body must be typed with the fresh index y : NAT added. *)
      admit. }
    { (* se_iter_sup_good *)
      move=> s e y n eps ess Hf Hn Hs env e' T Hst [<-] H.
      have [X [it' [t0 [Hi [_ [Hps [He [Ht0 Heq]]]]]]]] := gen_iter H.
      have [_ [Hit HX]] := inv_iter_sup Hi; subst it' X.
      apply: oke_conv _ Heq; apply: oke_list _ (Ht0).
      apply List.Forall_map.
      apply: Forall_iota => i _; rewrite add0n => Hi'.
      have Hb := subst_pulls_idx i (pull_rows (VarE y) Hps Hf Hn Hi') He Ht0.
      rewrite List.map_map in Hb; exact: Hb. }
    { (* se_iter_sup_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* se_call_apply *)
      (* MATCH: CALL has type subst_typ sbst t, the MATCH over the clauses has
         type t in env @@ paramenv ps. *)
      admit. }
    { (* se_cvt_good *)
      move=> s n nt1 nt2 n' Hc Hs env e' T Hst [<-] H.
      have [_ Heq] := gen_cvt H.
      rewrite -(num_cvt_typ Hc) in Heq; exact: oke_conv (ok_num env n') Heq. }
    { (* se_cvt_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* se_sub_refl *)
      move=> s e t Hs env e' T Hst [<-] H.
      have [He [_ Heq]] := gen_sub H; exact: oke_conv He Heq. }
    { (* se_sub_sub *)
      (* SUBTYP *)
      admit. }
    { (* se_sub_tup *)
      (* SUBTYP and DEPTUP. *)
      admit. }
    { (* se_sub_opt *)
      (* SUBTYP *)
      admit. }
    { (* se_sub_list *)
      (* SUBTYP *)
      admit. }
    { (* se_sub_str *)
      (* SUBTYP *)
      admit. }
    { (* se_sub_inj *)
      (* SUBTYP *)
      admit. }
    { (* se_match_match *)
      (* MATCHINV: the per-pair ok_argmatch forgets how later parameters depend
         on earlier ones; needs a list-level invariant (ok_args on both sides)
         before subst_clause applies. *)
      admit. }
    { (* se_match_fail *)
      move=> s args qs args' e prs cs sbst _ _ Hs env e' T Hst [<-] H.
      have [ps [sb [t0 [Ha [Hps [Hf Heq]]]]]] := gen_match H.
      inversion Hf; subst.
      exact: oke_conv (oke_match Ha Hps ltac:(eassumption)) Heq. }
    { (* se_match_guess *)
      move=> s args qs args' e prs cs sbst Hsub ep Hs env e' T Hst [<-] H; subst s.
      have [ps [sb [t0 [Ha [Hps [Hf Heq]]]]]] := gen_match H.
      inversion Hf as [|? ? Hc Hcs]; subst.
      have Hc' := subst_clause Hc (@ok_subst_weaken env (paramenv ps) _ _ Hsub).
      apply: oke_conv _ Heq; apply: oke_match Ha Hps _; constructor => //. }
    { (* se_match_true *)
      move=> s e cs Hs env e' T Hst [<-] H.
      have [ps [sb [t0 [Ha [_ [Hf Heq]]]]]] := gen_match H.
      inversion Ha; subst.
      inversion Hf as [|c cs' Hc _]; subst.
      inversion Hc as [env0 qs args e0 prs ps t sbst env' Hq Ha' Hpr He]; subst.
      inversion Hpr; subst.
      rewrite paramenv_nil !append_env_empty_r in He.
      exact: oke_conv He Heq. }
    { (* se_match_false *)
      move=> s e prs cs Hs env e' T Hst [<-] H.
      have [ps [sb [t0 [Ha [Hps [Hf Heq]]]]]] := gen_match H.
      inversion Hf; subst.
      exact: oke_conv (oke_match Ha Hps ltac:(eassumption)) Heq. }
    { (* se_if_true *)
      move=> s e2 e3 Hs env e' T Hst [<-] H.
      have [t0 [_ [H2 [_ Heq]]]] := gen_if H; exact: oke_conv H2 Heq. }
    { (* se_if_false *)
      move=> s e2 e3 Hs env e' T Hst [<-] H.
      have [t0 [_ [_ [H3 Heq]]]] := gen_if H; exact: oke_conv H3 Heq. }
    { (* se_un_ctx *)
      move=> s op e oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_un => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_bin_ctx1 *)
      move=> s op e1 e2 oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_bin1 => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_bin_ctx2 *)
      move=> s op e1 e2 oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_bin2 => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_cmp_ctx1 *)
      move=> s op e1 e2 oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_cmp1 => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_cmp_ctx2 *)
      move=> s op e1 e2 oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_cmp2 => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_opt_ctx *)
      move=> s e oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_opt => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_list_ctx *)
      move=> s es n e oe Hn H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_list Hn _ => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_tup_ctx *)
      (* DEPTUP: the later components are typed with this one substituted. *)
      admit. }
    { (* se_str_ctx1 *)
      move=> s t fs ot H0 Hs env e' T Hst Ho H; case: ot H0 Ho => [t'|] H0 //= [<-]; subst s.
      have [tfs [Ht [Hx [Ha [Hf [Hq Heq]]]]]] := gen_str H.
      apply: oke_conv _ (eq_typ_trans Heq (step_eq H0)).
      eapply oke_str; try eassumption.
      - exact: pres_typ _ _ _ H0 Hs env t' erefl erefl Ht.
      - by apply: (expand_typ_step H0 Hx). }
    { (* se_str_ctx2 *)
      move=> s t fs n f ofd Hn H0 Hs env e' T Hst Ho H; case: ofd H0 Ho => [f'|] H0 //= [<-]; subst s.
      have [tfs [Ht [Hx [Ha [Hf [Hq Heq]]]]]] := gen_str H.
      have IH := pres_expfield _ _ _ H0 Hs env f'.
      have [tf [Htf Hte]] := Forall2_nth_r Hf Hn.
      have [_ Hf'] := IH (tf_typ tf) erefl erefl.
      have [Hte' Hq'] := Hf' (conj Hte (Forall_nth Hq Hn)).
      apply: oke_conv _ Heq.
      eapply oke_str; try eassumption.
      - apply: (Forall2_update_r Ha Hn) => tf0 _ Hat.
        have [Hat' _] := IH (tf_typ tf0) erefl erefl; by rewrite Hat'.
      - apply: (Forall2_update_r Hf Hn) => tf0 Htf0 _.
        rewrite Htf in Htf0; case: Htf0 => <-; exact: Hte'.
      - apply Forall_update; [exact: Hq | exact: Hq']. }
    { (* se_inj_ctx1 *)
      move=> s t m e q ot H0 Hs env e' T Hst Ho H; case: ot H0 Ho => [t'|] H0 //= [<-]; subst s.
      have [tcs [qs' [t1 [prs' [Ht [Hx [Hin [He [Hq Heq]]]]]]]]] := gen_inj H.
      apply: oke_conv _ (eq_typ_trans Heq (step_eq H0)).
      eapply oke_inj; try eassumption.
      - exact: pres_typ _ _ _ H0 Hs env t' erefl erefl Ht.
      - by apply: (expand_typ_step H0 Hx). }
    { (* se_inj_ctx2 *)
      move=> s t m e q oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_inj => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_inj_ctx3 *)
      move=> s t m e qp oqp H0 Hs env e' T Hst Ho H; case: oqp H0 Ho => [qp'|] H0 //= [<-]; subst s.
      have [tcs [qs' [t1 [prs' [Ht [Hx [Hin [He [Hq Heq]]]]]]]]] := gen_inj H.
      inversion Hq as [|? Hq1]; subst.
      apply: oke_conv _ Heq.
      eapply oke_inj; try eassumption.
      apply: opt_some; exact: pres_quantprems _ _ _ H0 Hs env qp' erefl erefl Hq1. }
    { (* se_lift_ctx *)
      move=> s e oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_lift => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_len_ctx *)
      move=> s e oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_len => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_mem_ctx1 *)
      move=> s e1 e2 oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_mem1 => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_mem_ctx2 *)
      move=> s e1 e2 oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_mem2 => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_cat_ctx1 *)
      move=> s e1 e2 oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_cat1 => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_cat_ctx2 *)
      move=> s e1 e2 oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_cat2 => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_sel_ctx *)
      (* DEPTUP: the type of ProjE e n mentions ProjE e i, which becomes ProjE e' i. *)
      admit. }
    { (* se_acc_ctx1 *)
      move=> s e p oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_acc => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_acc_ctx2 *)
      move=> s e p op H0 Hs env e' T Hst Ho H; case: op H0 Ho => [p'|] H0 //= [<-]; subst s.
      have [t0 [t1 [He [Hp Heq]]]] := gen_acc H.
      exact: oke_conv (oke_acc He (pres_path _ _ _ H0 Hs env p' t0 t1 erefl erefl Hp)) Heq. }
    { (* se_upd_ctx1 *)
      move=> s e1 p e2 oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_upd1 => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_upd_ctx2 *)
      move=> s e1 p e2 op H0 Hs env e' T Hst Ho H; case: op H0 Ho => [p'|] H0 //= [<-]; subst s.
      have [t1 [t2 [He1 [He2 [Hp Heq]]]]] := gen_upd H.
      exact: oke_conv (oke_upd He1 He2 (pres_path _ _ _ H0 Hs env p' t1 t2 erefl erefl Hp)) Heq. }
    { (* se_upd_ctx3 *)
      move=> s e1 p e2 oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_upd3 => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_iter_ctx1 *)
      move=> s e it eps oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_iter => env' t0 Hst'; exact: pres_exp _ _ _ H0 Hs env' e'' t0 Hst' erefl. }
    { (* se_iter_ctx2 *)
      move=> s e it eps oit H0 Hs env e' T Hst Ho H; case: oit H0 Ho => [it'|] H0 //= [<-]; subst s.
      have [X [it2 [t0 [Hi [Ht [Hp [He [Ht0 Heq]]]]]]]] := gen_iter H.
      exact: oke_conv (oke_iter (pres_iter _ _ _ H0 Hs env it' it2 X erefl erefl Hi) Ht Hp He Ht0) Heq. }
    { (* se_iter_ctx3 *)
      (* CONV: the body is typed with the pulled variable at its old type. *)
      admit. }
    { (* se_call_ctx *)
      (* ARGS *)
      admit. }
    { (* se_cvt_ctx *)
      move=> s e nt1 nt2 oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_cvt => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_sub_ctx1 *)
      move=> s e t1 t2 oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_sub => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
    { (* se_sub_ctx2 *)
      (* SUBTYP: sub_typ env t1 t2 must carry over to the reduct of t1. *)
      admit. }
    { (* se_sub_ctx3 *)
      (* SUBTYP: sub_typ env t1 t2 must carry over to the reduct of t2. *)
      admit. }
    { (* se_match_ctx1 *)
      (* ARGS *)
      admit. }
    { (* se_match_ctx2 *)
      (* BINDER: the clauses are typed in env @@ paramenv ps. *)
      admit. }
    { (* se_if_ctx *)
      move=> s e1 e2 e3 oe H0 Hs env e' T Hst Ho; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      apply: repl_if => t0; exact: pres_exp _ _ _ H0 Hs env e'' t0 erefl erefl. }
  }
  { (* step_expfield *)
    case: H => {s f ofd}.
    { (* sef_ctx1 *)
      move=> s a e q oe H0 Hs env f' t Hst Ho; case: oe H0 Ho => [e'|] H0 //= [<-]; subst s.
      split => // -[He Hq]; split => //.
      exact: pres_exp _ _ _ H0 Hs env e' t erefl erefl He. }
    { (* sef_ctx2 *)
      move=> s a e qp oqp H0 Hs env f' t Hst Ho; case: oqp H0 Ho => [qp'|] H0 //= [<-]; subst s.
      split => // -[He Hq]; split => //.
      rewrite /ef_qpr /= in Hq *; inversion Hq as [|? Hq1]; subst.
      apply: opt_some; exact: pres_quantprems _ _ _ H0 Hs env qp' erefl erefl Hq1. }
  }
  { (* step_path *)
    case: H => {s p op}.
    { (* spt_the_ctx *)
      move=> s p op H0 Hs env p'' t t' Hst Ho Hp; case: op H0 Ho => [p'|] H0 //= [<-]; subst s.
      have [t0 [Hp0 Heq]] := gen_path_the Hp.
      exact: okpt_conv (okpt_the (pres_path _ _ _ H0 Hs env p' _ _ erefl erefl Hp0)) Heq. }
    { (* spt_idx_ctx1 *)
      move=> s p e op H0 Hs env p'' t t' Hst Ho Hp; case: op H0 Ho => [p'|] H0 //= [<-]; subst s.
      have [t0 [Hp0 [He Heq]]] := gen_path_idx Hp.
      exact: okpt_conv (okpt_idx (pres_path _ _ _ H0 Hs env p' _ _ erefl erefl Hp0) He) Heq. }
    { (* spt_idx_ctx2 *)
      move=> s p e oe H0 Hs env p'' t t' Hst Ho Hp; case: oe H0 Ho => [e'|] H0 //= [<-]; subst s.
      have [t0 [Hp0 [He Heq]]] := gen_path_idx Hp.
      exact: okpt_conv (okpt_idx Hp0 (pres_exp _ _ _ H0 Hs env e' _ erefl erefl He)) Heq. }
    { (* spt_slice_ctx1 *)
      move=> s p e1 e2 op H0 Hs env p'' t t' Hst Ho Hp; case: op H0 Ho => [p'|] H0 //= [<-]; subst s.
      have [t0 [Hp0 [He1 [He2 Heq]]]] := gen_path_slice Hp.
      exact: okpt_conv (okpt_slice (pres_path _ _ _ H0 Hs env p' _ _ erefl erefl Hp0) He1 He2) Heq. }
    { (* spt_slice_ctx2 *)
      move=> s p e1 e2 oe H0 Hs env p'' t t' Hst Ho Hp; case: oe H0 Ho => [e'|] H0 //= [<-]; subst s.
      have [t0 [Hp0 [He1 [He2 Heq]]]] := gen_path_slice Hp.
      exact: okpt_conv (okpt_slice Hp0 (pres_exp _ _ _ H0 Hs env e' _ erefl erefl He1) He2) Heq. }
    { (* spt_slice_ctx3 *)
      move=> s p e1 e2 oe H0 Hs env p'' t t' Hst Ho Hp; case: oe H0 Ho => [e'|] H0 //= [<-]; subst s.
      have [t0 [Hp0 [He1 [He2 Heq]]]] := gen_path_slice Hp.
      exact: okpt_conv (okpt_slice Hp0 He1 (pres_exp _ _ _ H0 Hs env e' _ erefl erefl He2)) Heq. }
    { (* spt_dot_ctx *)
      move=> s p a op H0 Hs env p'' t t' Hst Ho Hp; case: op H0 Ho => [p'|] H0 //= [<-]; subst s.
      have [t0 [x [args [tfs [qs [prs [Hp0 [Hx [Hin Heq]]]]]]]]] := gen_path_dot Hp.
      exact: okpt_conv (okpt_dot (pres_path _ _ _ H0 Hs env p' _ _ erefl erefl Hp0) Hx Hin) Heq. }
    { (* spt_proj_ctx *)
      move=> s p m op H0 Hs env p'' t t' Hst Ho Hp; case: op H0 Ho => [p'|] H0 //= [<-]; subst s.
      have [t0 [x [args [tcs [qs [prs [Hp0 [Hx [Hin Heq]]]]]]]]] := gen_path_proj Hp.
      exact: okpt_conv (okpt_proj (pres_path _ _ _ H0 Hs env p' _ _ erefl erefl Hp0) Hx Hin) Heq. }
  }
  { (* step_argmatch *)
    case: H => {s qs ams sbst oqa}.
    { (* sam_plain *)
      move=> s qs ams oams H0 Hs env qs' ams' Hst Ho Hq Hf; case: oams H0 Ho => [ams''|] H0 //= [<- <-]; subst s.
      split => //; split; last exact: ok_subst_empty Hq.
      exact: pres_argmatch_plain _ _ _ H0 Hs env qs ams'' erefl erefl Hf. }
    { (* sam_ctx *)
      (* SUBST and MATCHINV: q2s and am2s are substituted by sbst; needs the
         substitution lemma for ok_param/ok_arg. *)
      admit. }
    { (* sam_ctx_fail: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* sam_typ *)
      move=> s x t Hs env qs' ams' Hst [<- <-] Hq Hf; subst s.
      split; first exact: okpas_nil.
      split; first by constructor.
      rewrite paramenv_nil append_env_empty_r.
      inversion Hf as [|? ? Hm _]; subst.
      have [p [sb1 [sb2 [H1 _]]]] := Hm.
      inversion H1; subst.
      apply: (@ok_subst_one _ (TypP x) (TypA t) _ _ erefl).
      apply: oka_typ; eassumption. }
    { (* sam_exp *)
      move=> s x t e Hs env qs' ams' Hst [<- <-] Hq Hf; subst s.
      split; first exact: okpas_nil.
      split; first by constructor.
      rewrite paramenv_nil append_env_empty_r.
      inversion Hf as [|? ? Hm _]; subst.
      have [p [sb1 [sb2 [H1 H2]]]] := Hm.
      have [x1 [t1 [Hp [_ He]]]] := inv_arg_exp H1; subst p.
      have [x2 [t2 [Hp2 [_ Hv]]]] := inv_arg_exp H2; case: Hp2 => ? ?; subst x2 t2.
      (* the pattern VAR x has the type of the quantifier x : t *)
      have [t3 [Hl Heq]] := gen_var Hv.
      rewrite lookup_param_exp in Hl; case: Hl => ?; subst t3.
      rewrite store_app in Heq; last exact: vars_only_param_exp.
      apply: (@ok_subst_one _ (ExpP x t) (ExpA e) _ _ erefl).
      apply: oka_exp; exact: conv He Heq. }
    { (* sam_fun *)
      (* SUBTYP: the argument fits some parameter p whose type is a subtype of
         the quantifier; instantiating the quantifier needs the argument at the
         quantifier itself (contravariance of sub_params). *)
      admit. }
    { (* sam_gram *)
      (* SUBTYP: the argument fits some parameter p whose type is a subtype of
         the quantifier; instantiating the quantifier needs the argument at the
         quantifier itself (contravariance of sub_params). *)
      admit. }
    { (* sam_exp_exp *)
      move=> s qs e e' sbst oems H0 Hs env qs' ams' Hst Ho Hq Hf; case: oems H0 Ho => [[qs'' ems'']|] H0 //= [<- <-]; subst s.
      inversion Hf as [|? ? Hm _]; subst.
      have [p [sb1 [sb2 [H1 H2]]]] := Hm.
      have [x [t [Hp [_ He]]]] := inv_arg_exp H1; subst p.
      have [x' [t' [Hp' [_ He']]]] := inv_arg_exp H2; case: Hp' => ? ?; subst x' t'.
      have Hem : List.Forall (ok_expmatch env qs) [(e, e')] by constructor => //; exists t.
      have [Hq' [Hf' Hsub]] := pres_expmatch _ _ _ _ _ H0 Hs env qs'' ems'' erefl erefl Hq Hem.
      split => //; split => //.
      apply List.Forall_map; apply: List.Forall_impl Hf' => -[e1 e2] [t1 [He1 He2]].
      exists (ExpP x t1), (subst_svar x e1), (subst_svar x e2); split; exact: oka_exp. }
  }
  { (* step_argmatch_plain *)
    case: H => {s ams oams}.
    { (* samp_ctx1 *)
      move=> s a a' oa H0 Hs env qs ams' Hst Ho Hf; case: oa H0 Ho => [a''|] H0 //= [<-]; subst s.
      inversion Hf as [|? ? Hm _]; subst.
      have [p [sb1 [sb2 [H1 H2]]]] := Hm.
      have [sb' H1'] := pres_arg _ _ _ H0 Hs env a'' p sb1 erefl erefl H1.
      constructor => //; by exists p, sb', sb2. }
    { (* samp_ctx2 *)
      (* BINDER: the pattern is typed in env @@ paramenv qs. *)
      admit. }
  }
  { (* step_expmatch *)
    case: H => {s qs ems sbst oqe}.
    { (* sem_plain *)
      move=> s qs ems oems H0 Hs env qs' ems' Hst Ho Hq Hf; case: oems H0 Ho => [ems''|] H0 //= [<- <-]; subst s.
      split => //; split; last exact: ok_subst_empty Hq.
      exact: pres_expmatch_plain _ _ _ H0 Hs env qs ems'' erefl erefl Hf. }
    { (* sem_ctx *)
      (* SUBST and MATCHINV: q2s and am2s are substituted by sbst; needs the
         substitution lemma for ok_param/ok_arg. *)
      admit. }
    { (* sem_ctx_fail: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* sem_iter_quest_none *)
      (* PATTERN and SUBST: the iteration pattern is unrolled with fresh quantifiers. *)
      admit. }
    { (* sem_iter_quest_some *)
      (* PATTERN and SUBST: the iteration pattern is unrolled with fresh quantifiers. *)
      admit. }
    { (* sem_iter_sup *)
      (* PATTERN and SUBST: the iteration pattern is unrolled with fresh quantifiers. *)
      admit. }
  }
  { (* step_expmatch_plain *)
    case: H => {s ems oems}.
    { (* semp_ctx1 *)
      move=> s e e' oe H0 Hs env qs ems' Hst Ho Hf; case: oe H0 Ho => [e''|] H0 //= [<-]; subst s.
      inversion Hf as [|? ? Hm _]; subst.
      have [t [H1 H2]] := Hm.
      constructor => //; exists t; split => //.
      exact: pres_exp _ _ _ H0 Hs env e'' t erefl erefl H1. }
    { (* semp_ctx2 *)
      (* BINDER: the pattern is typed in env @@ paramenv qs. *)
      admit. }
    { (* semp_eq *)
      move=> s v Hs env qs ems' Hst [<-] _; constructor. }
    { (* semp_unplus_good *)
      (* PATTERN *)
      admit. }
    { (* semp_unplus_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* semp_unminus_good *)
      (* PATTERN *)
      admit. }
    { (* semp_unminus_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* semp_cvt_good *)
      (* PATTERN *)
      admit. }
    { (* semp_cvt_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* semp_tup *)
      (* PATTERN and DEPTUP. *)
      admit. }
    { (* semp_inj_good *)
      (* PATTERN *)
      admit. }
    { (* semp_inj_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* semp_opt_good *)
      (* PATTERN *)
      admit. }
    { (* semp_opt_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* semp_list_good *)
      (* PATTERN *)
      admit. }
    { (* semp_list_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* semp_lift_good *)
      (* PATTERN *)
      admit. }
    { (* semp_lift_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* semp_cat_left_good *)
      (* PATTERN *)
      admit. }
    { (* semp_cat_left_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* semp_cat_right_good *)
      (* PATTERN *)
      admit. }
    { (* semp_cat_right_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* semp_str *)
      (* PATTERN *)
      admit. }
    { (* semp_iter_plus_good *)
      (* PATTERN *)
      admit. }
    { (* semp_iter_plus_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* semp_iter_star *)
      (* PATTERN and WEAKEN. *)
      admit. }
    { (* semp_sub_sub *)
      (* PATTERN and SUBTYP. *)
      admit. }
    { (* semp_sub_tup *)
      (* PATTERN, SUBTYP and DEPTUP (the DSL rule looks suspicious, see semantics.v). *)
      admit. }
  }
  { (* step_arg *)
    case: H => {s a oa}.
    { (* sa_exp_ctx *)
      move=> s e oe H0 Hs env a' p sb Hst Ho Ha; case: oe H0 Ho => [e'|] H0 //= [<-]; subst s.
      have [x [t [-> [_ He]]]] := inv_arg_exp Ha.
      eexists; apply: oka_exp; exact: pres_exp _ _ _ H0 Hs env e' t erefl erefl He. }
    { (* sa_typ_ctx *)
      move=> s t ot H0 Hs env a' p sb Hst Ho Ha; case: ot H0 Ho => [t'|] H0 //= [<-]; subst s.
      have [x [-> [_ Ht]]] := inv_arg_typ Ha.
      eexists; apply: oka_typ; exact: pres_typ _ _ _ H0 Hs env t' erefl erefl Ht. }
  }
  { (* step_param *)
    case: H => {s p op}.
    { (* spa_exp_ctx *)
      move=> s x t ot H0 Hs env p' Hst Ho Hp; case: ot H0 Ho => [t'|] H0 //= [<-]; subst s.
      apply: okpa_exp; exact: pres_typ _ _ _ H0 Hs env t' erefl erefl (inv_param_exp Hp). }
    { (* spa_fun_ctx1 *)
      (* PARAMS *)
      admit. }
    { (* spa_fun_ctx2 *)
      (* BINDER: the result type is typed in env @@ paramenv ps. *)
      admit. }
    { (* spa_gram_ctx1 *)
      (* PARAMS *)
      admit. }
    { (* spa_gram_ctx2 *)
      (* BINDER: as spa_fun_ctx2. *)
      admit. }
  }
  { (* step_prems *)
    case: H => {s prs sbst ops}.
    { (* sp_ctx *)
      (* PREMS and SUBST: the later premises are substituted by sbst and refreshed. *)
      admit. }
    { (* sp_ctx_fail: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* sp_rel *)
      (* SUBST: the rule instantiated by sa and sbst (and the store invariant
         for relations). *)
      admit. }
    { (* sp_if_true *)
      move=> s Hs env prs' X Hst [<-] Hp.
      have [X1 [Hp1 ->]] := inv_prems_one Hp.
      have [_ ->] := inv_prem_if Hp1.
      exists env_empty; split; first exact: okprs_nil.
      rewrite [env_empty @@ env_empty]append_env_empty_r; exact: ok_bindsubst_empty. }
    { (* sp_else *)
      move=> s Hs env prs' X Hst [<-] Hp.
      have [X1 [Hp1 ->]] := inv_prems_one Hp.
      inversion Hp1; subst.
      exists (env_empty @@ env_empty); split; last exact: ok_bindsubst_empty.
      apply: okprs_cons; last exact: okprs_nil.
      apply: okpr_if; exact: oke_bool. }
    { (* sp_let *)
      (* SUBST: each bound variable is replaced by a MATCH that extracts it. *)
      admit. }
    { (* sp_not_true *)
      move=> s Hs env prs' X Hst [<-] Hp.
      have [X1 [Hp1 ->]] := inv_prems_one Hp.
      have [_ ->] := inv_prem_neg Hp1.
      exists (env_empty @@ env_empty); split; last exact: ok_bindsubst_empty.
      apply: okprs_cons; last exact: okprs_nil.
      apply: okpr_if; exact: oke_bool. }
    { (* sp_not_false *)
      move=> s Hs env prs' X Hst [<-] Hp.
      have [X1 [Hp1 ->]] := inv_prems_one Hp.
      have [_ ->] := inv_prem_neg Hp1.
      exists (env_empty @@ env_empty); split; last exact: ok_bindsubst_empty.
      apply: okprs_cons; last exact: okprs_nil.
      apply: okpr_if; exact: oke_bool. }
    { (* sp_iter_quest_none *)
      (* REGULAR: OPT eps needs Ok_typ of the element type t2 of each push. *)
      admit. }
    { (* sp_iter_quest_some *)
      (* SUBST: as se_iter_quest_some, for a premise: needs subst_pulls for
         ok_prem and the bindings of the pushes. *)
      admit. }
    { (* sp_iter_quest_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* sp_iter_plus *)
      move=> s pr eps pus ess es0 ess' _ _ _ Hs env prs' X Hst [<-] Hp.
      have [X1 [Hp1 ->]] := inv_prems_one Hp.
      inversion Hp1; subst.
      match goal with Hi : ok_iter _ I_PLUS _ _ |- _ => inversion Hi; subst end.
      eexists; split; last exact: ok_bindsubst_empty.
      apply: okprs_cons; last exact: okprs_nil.
      eapply okpr_iter; try eassumption; exact: oki_star. }
    { (* sp_iter_star *)
      (* WEAKEN: as se_iter_star. *)
      admit. }
    { (* sp_iter_sup_good *)
      (* SUBST: as se_iter_sup_good, for a premise and its pushes. *)
      admit. }
    { (* sp_iter_sup_bad: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* sp_if_ctx *)
      move=> s e oe H0 Hs env prs' X Hst Ho Hp; case: oe H0 Ho => [e'|] H0 //= [<-]; subst s.
      have [X1 [Hp1 ->]] := inv_prems_one Hp.
      have [He ->] := inv_prem_if Hp1.
      exists (env_empty @@ env_empty); split; last exact: ok_bindsubst_empty.
      apply: okprs_cons; last exact: okprs_nil.
      apply: okpr_if; exact: pres_exp _ _ _ H0 Hs env e' _ erefl erefl He. }
    { (* sp_let_ctx1 *)
      (* PARAMS *)
      admit. }
    { (* sp_let_ctx2 *)
      (* BINDER: e1 is typed in env @@ paramenv qs. *)
      admit. }
    { (* sp_let_ctx3 *)
      move=> s qs e1 e2 oe H0 Hs env prs' X Hst Ho Hp; case: oe H0 Ho => [e2'|] H0 //= [<-]; subst s.
      have [X1 [Hp1 ->]] := inv_prems_one Hp.
      have [t [He1 [He2 ->]]] := inv_prem_let Hp1.
      exists (paramenv qs @@ env_empty); split; last exact: ok_bindsubst_empty.
      apply: okprs_cons; last exact: okprs_nil.
      eapply okpr_let; [exact: He1 | exact: pres_exp _ _ _ H0 Hs env e2' t erefl erefl He2]. }
    { (* sp_not_ctx *)
      (* PREMS: the inner step may bind variables, NegPr needs none. *)
      admit. }
    { (* sp_not_ctx_fail: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* sp_iter_ctx1 *)
      (* PREMS and SUBST: the pushes are substituted by sbst. *)
      admit. }
    { (* sp_iter_ctx_fail1: a failure, there is no result to type *)
      by move=> *; discriminate. }
    { (* sp_iter_ctx2 *)
      move=> s pr it eps pus oit H0 Hs env prs' X Hst Ho Hp; case: oit H0 Ho => [it'|] H0 //= [<-]; subst s.
      have [X1 [Hp1 ->]] := inv_prems_one Hp.
      inversion Hp1; subst.
      match goal with Hi : ok_iter _ it _ _ |- _ =>
        have Hi' := pres_iter _ _ _ H0 Hs env it' _ _ erefl erefl Hi end.
      eexists; split; last exact: ok_bindsubst_empty.
      apply: okprs_cons; last exact: okprs_nil.
      eapply okpr_iter; eassumption. }
    { (* sp_iter_ctx3 *)
      (* CONV: as se_iter_ctx3. *)
      admit. }
    { (* sp_iter_ctx4 *)
      (* PREMS and CONV: the type of a push is part of the bound environment. *)
      admit. }
  }
  { (* step_quantprems *)
    case: H => {s qp oqp}.
    { (* sqp_guess *)
      move=> s qs prs sbst prs' s' av Hsub Hr _ Hs env qp' Hst [<-] Hq; subst s.
      apply: subst_quantprems_inst Hq _ Hr.
      have := @ok_subst_weaken env env_empty _ _ Hsub; by rewrite append_env_empty_r. }
    { (* sqp_ctx *)
      (* BINDER: the premises are typed in env @@ paramenv qs. *)
      admit. }
  }
  { (* step_inst *)
    case: H => {s i oi}.
    { (* sti_ctx1 *)
      (* PARAMS *)
      admit. }
    { (* sti_ctx2 *)
      (* ARGS and BINDER. *)
      admit. }
  }
  { (* step_clause *)
    case: H => {s c oc}.
    { (* stc_ctx1 *)
      (* PARAMS *)
      admit. }
    { (* stc_ctx2 *)
      (* ARGS and BINDER. *)
      admit. }
    { (* stc_ctx3 *)
      (* BINDER *)
      admit. }
    { (* stc_ctx4 *)
      (* BINDER and SUBST: the body is substituted by sbst. *)
      admit. }
  }
  { (* reduce_typ *)
    case: H => {s t ot}.
    { (* rt_refl *)
      by move=> s t Hs env t' Hst [<-]. }
    { (* rt_step *)
      move=> s t t1 ot H1 H2 Hs env t' Hst Ho Ht.
      exact: pres_reduce _ _ _ H2 Hs env t' Hst Ho (pres_typ _ _ _ H1 Hs env t1 Hst erefl Ht). }
    { (* rt_fail: a failure, there is no result to type *)
      by move=> *; discriminate. }
  }
  { (* expand_typ *)
    case: H => {s t dt}.
    { (* et_plain *)
      move=> s t t' H1 Hs env Hst Ht.
      apply: okd_alias; exact: pres_reduce _ _ _ H1 Hs env t' Hst erefl Ht. }
    { (* et_def *)
      move=> s t x dt insts H1 Hs env Hst Ht.
      have Hm := pres_reduce _ _ _ H1 Hs env _ Hst erefl Ht.
      have [ps [insts' [sb [_ [_ Hi]]]]] := inv_typ_match Hm.
      inversion Hi as [|? ? Hi1 _]; subst.
      have [sb' [_ [_ Hd]]] := inv_inst Hi1.
      by rewrite paramenv_nil append_env_empty_r in Hd. }
  }
Admitted.

Theorem preservation s e e' :
  ok_store s -> step_exp s e (Some e') ->
  forall env t, env_to_store env = s -> ok_exp env e t -> ok_exp env e' t.
Proof. move=> Hs H env t Hst; exact: pres_exp H Hs env e' t Hst erefl. Qed.

Corollary preservation_reduce s e e' :
  ok_store s -> reduce_exp s e (Some e') ->
  forall env t, env_to_store env = s -> ok_exp env e t -> ok_exp env e' t.
Proof.
  move=> Hs H env t Hst; move: Hs Hst; remember (Some e') as o eqn:Ho.
  induction H as [s0 e0|s0 e0 e1 o0 Hst0 _ IH|s0 e0 _] => Hs Hst Ht.
  - by case: Ho => <-.
  - apply: IH => //.
    eapply preservation; [exact: Hs | exact: Hst0 | exact: Hst | exact: Ht].
  - discriminate.
Qed.

Corollary preservation_typ s t t' :
  ok_store s -> reduce_typ s t (Some t') ->
  forall env, env_to_store env = s -> ok_typ env t -> ok_typ env t'.
Proof. move=> Hs H env Hst; exact: pres_reduce H Hs env t' Hst erefl. Qed.

(* Preservation does not hold for all of step_exp: SUB on naturals is typed
   at int (Ok_numbinop allows any result type above int), but $numbin keeps
   the operand type nat. *)
Lemma sub_counterexample s env :
  let e := BinE (NumBinop SubOp) (NumE (NatE (N.of_nat 1))) (NumE (NatE (N.of_nat 0))) in
  ok_exp env e (NumT IntT) /\ step_exp s e (Some (NumE (NatE (N.of_nat 1)))) /\
  ~ ok_exp env (NumE (NatE (N.of_nat 1))) (NumT IntT).
Proof.
  split; [|split].
  - eapply oke_bin_num; [exact: oke_nat | exact: oke_nat |].
    apply: ok_binop_sub; constructor.
  - by apply: se_bin_num.
  - by move/gen_num/eq_typ_num.
Qed.

End Preservation.
