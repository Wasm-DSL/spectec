EXT = spectec
LOG = _log

SPECDIR = ../../specification
SPECCLONE = ../_specification
SPECS = $(shell ls -d $(SPECDIR)/wasm-*)
SPECFILES = $(shell ls $(SPECS:%=%/*.$(EXT)))

# Main targets

.PHONY: all

all: test


# Test

.PHONY: test

test: $(SPECCLONE)
	dune runtest


# Specification

$(SPECCLONE): $(SPECFILES)
	@(cd ..; make _specification)


# Cleanup

.PHONY: clean distclean

clean:
	rm -f $(LOG)

distclean: clean