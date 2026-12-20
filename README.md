# varj_rocq

[![Build](https://github.com/jgaltidor/varj_rocq/actions/workflows/build.yml/badge.svg)](https://github.com/jgaltidor/varj_rocq/actions/workflows/build.yml)

A mechanization of **VarJ** in the [Rocq Prover](https://rocq-prover.org/) (formerly Coq), with machine-checked proofs of its type soundness: progress and subject reduction.

> [!TIP]
> **Learn with Claude: `/walkthrough`.** If you use [Claude Code](https://claude.com/claude-code), type `/walkthrough` and Claude takes you through a proof one tactic at a time, showing the proof state before and after each step and explaining why it's there. In the devcontainer, Claude moves your editor to each step, so you can see the same state in VS Code's **Rocq Goals** tab. To start:
>
> 1. Clone this repository, open it in VS Code and choose **Reopen in Container** (you need Docker and the Dev Containers extension).
> 2. Open Claude: click the Claude button in VS Code (the Claude Code panel), or run `claude` in VS Code's terminal.
> 3. Type `/walkthrough value_new_cons`, or just `/walkthrough` to choose.
>
> The [quick start](QUICKSTART.md#walkthrough) has the details.

VarJ is a core calculus for Java-like generics that combines **definition-site variance** (variance annotations on class type parameters, as in Scala or C#) with **use-site variance** (Java wildcards, modeled as existential types). It was introduced in:

> John Altidor, Christoph Reichenbach, and Yannis Smaragdakis. *Java Wildcards Meet Definition-Site Variance.* ECOOP 2012.

VarJ builds on TameFJ (Cameron, Drossopoulou, and Ernst, *A Model for Java with Wildcards*, ECOOP 2008). Type variables are encoded with **de Bruijn indices** and parallel substitution: an existential type binds a whole group of variables at once.

## Status

The development defines the full language (syntax, variance, subtyping, well-formedness, typing and reduction) and proves type soundness:

- **Progress** (`progress_holds` in `theories/Soundness.v`): a well-typed closed expression is a value or takes a step.
- **Subject reduction** (`subject_reduction_holds`): reduction preserves a closed expression's type.

Both assume only the class table `CT`, which `CT_ok` says is well formed; nothing is `Admitted`. `make check` verifies this for every lemma.

The proofs follow the hand proofs in TameFJ's soundness appendix and Appendix B of the author's dissertation ([references](docs/references.md)). Mechanizing them found gaps in the paper proofs, two of which make the theorems false as stated, and the encoding changes VarJ's rules slightly to close them. [How the paper rules are encoded](docs/rules.md) lists every deviation; [the roadmap](docs/roadmap.md) says how each part was proved.

## Building

New here? Start with the [quick start guide](QUICKSTART.md).

You need Rocq 9.2 or later. The easiest way to get it is the included devcontainer (`.devcontainer/`), which builds on the official `rocq/rocq-prover:9.2` image and adds the VsRocq language server and Claude Code. To step through the proofs in an editor, see [Stepping through the proofs](docs/stepping-through-proofs.md). Without a devcontainer, Docker alone works:

```sh
docker run --rm --platform linux/amd64 -v "$PWD":/w -w /w rocq/rocq-prover:9.2 make
```

With Rocq installed locally:

```sh
make                     # build everything
make theories/Typing.vo  # build one file and its dependencies
make check               # build, then fail if any lemma depends on an assumption other than CT
make clean
```

The build is driven by `_CoqProject`, which maps `theories/` to the logical path `VarJ`. A clean build takes about ten seconds.

## Layout

The files are in `theories/`, in dependency order:

| File | Contents |
| --- | --- |
| `Syntax.v` | Types (de Bruijn), renaming and substitution, expressions, values |
| `ClassTable.v` | Class declarations and the class table `CT` |
| `Variance.v` | The variance lattice and the variance of a type |
| `Subtyping.v`, `Lookup.v` | Subtyping (≺:, ⊏:, <:) and field and method lookup |
| `Wellform.v`, `Typing.v`, `Reduction.v` | Well-formedness, typing (expressions, methods, classes) and reduction |
| `SubtypingFacts.v`, `WellformFacts.v`, `UBound.v`, `WellformSubst.v`, `TypingFacts.v` | Renaming and substitution preserve subtyping, well-formedness and typing; ub refines subtyping |
| `ClassTableFacts.v` | What a well-formed class table gives the lemmas |
| `LookupFacts.v`, `MatchFacts.v` | Lookup under subtyping (subtype lifting) and the uniqueness of match |
| `TypingSubst.v` | Substitution preserves typing |
| `Inversion.v`, `Closing.v`, `MethodBody.v`, `InvkFacts.v` | Inversion, closing a method call's output context, method bodies, and calls on values |
| `Soundness.v` | Progress and subject reduction |

`trial/debruijn/` holds the trial that chose the encoding.

## History

A first encoding, with the locally nameless representation (Aydemir et al., *Engineering Formal Metatheory*, POPL 2008), was written for Coq 8.4 between 2013 and 2015 and stopped before the soundness proof; its last Coq 8.4 version is commit `6f11afb`. In 2026 it was ported to Rocq 9.2 and then replaced by the present development, which proves soundness. The last commit with the old files (`VarJ_*.v`) is `594931d`.

## Credits

The VarJ encoding is by John Altidor. The first encoding's early versions used `Atom.v` (Arthur Charguéraud and Brian Aydemir) and `Metatheory.v` (Bruno De Fraine's Cast-Free Featherweight Java development) for names and environments.

## License

Released under the MIT License; see [LICENSE](LICENSE).
