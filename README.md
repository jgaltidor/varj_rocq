# varj_rocq

[![Build](https://github.com/jgaltidor/varj_rocq/actions/workflows/build.yml/badge.svg)](https://github.com/jgaltidor/varj_rocq/actions/workflows/build.yml)

A mechanization of **VarJ** in the [Rocq Prover](https://rocq-prover.org/) (formerly Coq).

> [!TIP]
> **Learn with Claude: `/walkthrough`.** If you use [Claude Code](https://claude.com/claude-code), type `/walkthrough` and Claude takes you through a proof one tactic at a time, showing the proof state before and after each step and explaining why it's there. In the devcontainer, Claude moves your editor to each step, so you can see the same state in VS Code's **Rocq Goals** tab. To start:
>
> 1. Clone this repository, open it in VS Code and choose **Reopen in Container** (you need Docker and the Dev Containers extension).
> 2. Open Claude: click the Claude button in VS Code (the Claude Code panel), or run `claude` in VS Code's terminal.
> 3. Type `/walkthrough value_wide_from_forall`, or just `/walkthrough` to choose.
>
> The [quick start](QUICKSTART.md#walkthrough) has the details.

VarJ is a core calculus for Java-like generics that combines **definition-site variance** (variance annotations on class type parameters, as in Scala or C#) with **use-site variance** (Java wildcards, modeled as existential types). It was introduced in:

> John Altidor, Christoph Reichenbach, and Yannis Smaragdakis. *Java Wildcards Meet Definition-Site Variance.* ECOOP 2012.

VarJ builds on TameFJ (Cameron, Drossopoulou, and Ernst, *A Model for Java with Wildcards*, ECOOP 2008). Binders are encoded with the **locally nameless** representation (Aydemir et al., *Engineering Formal Metatheory*, POPL 2008).

## Status

This is an incomplete, exploratory development. It defines the full language: syntax, opening and substitution, variance, subtyping, well-formedness, typing, and reduction. It also proves a few metatheory lemmas. It does not prove type soundness, and two lemmas are left `Admitted`: one on weakening subtyping, one on moving entries between type contexts. The design notes that list the issues still open when work stopped are in the repo history: `git show dd6e750:archive/notes.txt`.

The soundness proof to mechanize already exists on paper, split across TameFJ's soundness proof and the VarJ appendix of the author's dissertation. [References for the soundness proof](docs/references.md) maps each lemma in both to the Rocq definitions it concerns, and suggests an order for proving them.

## Building

New here? Start with the [quick start guide](QUICKSTART.md).

You need Rocq 9.2 or later. The easiest way to get it is the included devcontainer (`.devcontainer/`), which builds on the official `rocq/rocq-prover:9.2` image and adds the VsRocq language server and Claude Code. To step through the proofs in an editor, see [Stepping through the proofs](docs/stepping-through-proofs.md). Without a devcontainer, Docker alone works:

```sh
docker run --rm --platform linux/amd64 -v "$PWD":/w -w /w rocq/rocq-prover:9.2 make
```

With Rocq installed locally:

```sh
make                 # build everything
make VarJ_Typing.vo  # build one file and its dependencies
make check           # build, then fail if any lemma depends on an unexpected assumption
make clean
```

The build is driven by `_CoqProject`, which maps the repository root to the logical path `VarJ`.

## Layout

| File | Contents |
| --- | --- |
| `VarJ_Env.v` | Atoms (natural numbers), freshness, and ordered association-list environments |
| `VarJ_Syntax.v` | Types, expressions, class tables, and contexts |
| `VarJ_OpenClose.v`, `VarJ_Substitution.v` | Locally nameless opening, local closure, and substitution |
| `VarJ_Variance.v` | The variance lattice and the variance-of-a-type judgment |
| `VarJ_Lookup.v` | Field and method lookup |
| `VarJ_Subtyping.v` | Subtyping |
| `VarJ_Wellform.v` | Well-formed types and contexts |
| `VarJ_Typing.v` | Expression, method, and class typing |
| `VarJ_Reduction.v` | Small-step reduction |
| `VarJ_Lemmas.v` | Metatheory lemmas (weakening, inversion) |

## History

The encoding was written for Coq 8.4 between 2013 and 2015, and was ported to Rocq 9.2 in 2026. The last Coq 8.4 version is commit `6f11afb`.

## Credits

The VarJ encoding is by John Altidor. Earlier versions used `Atom.v` (Arthur Charguéraud and Brian Aydemir) and `Metatheory.v` (Bruno De Fraine's Cast-Free Featherweight Java development) for names and environments. These were replaced by `VarJ_Env.v` in 2026.

## License

Released under the MIT License; see [LICENSE](LICENSE).
