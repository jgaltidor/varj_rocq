# Trial: VarJ with de Bruijn indices

A trial of the encoding planned for the rewrite. It's separate from the old development in the repository root, and CI doesn't build it. What it proves, and the gaps it found in the paper proofs, are in [`docs/references.md`](../../docs/references.md).

- `Syntax.v`: types, renaming and parallel substitution, and their equations.
- `Subtyping.v`: the three subtyping relations. Renaming and substitution preserve them (`sub_ren`, `sub_subst`).
- `Typing.v`: field and method lookup, and a typing core (T-Var, T-Field, T-Subs, T-Invk with explicit type arguments). Renaming preserves typing (`typing_ren`).

Build from this folder:

    docker run --rm --platform linux/amd64 -v "$PWD":/w -w /w rocq/rocq-prover:9.2 \
      sh -c 'rocq makefile -f _CoqProject -o Makefile.rocq && make -f Makefile.rocq'
