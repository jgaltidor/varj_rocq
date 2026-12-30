# varj_rocq

[![Build](https://github.com/jgaltidor/varj_rocq/actions/workflows/build.yml/badge.svg)](https://github.com/jgaltidor/varj_rocq/actions/workflows/build.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25465435.svg)](https://doi.org/10.5281/zenodo.25465435)

A mechanization of **VarJ** in the [Rocq Prover](https://rocq-prover.org/) (formerly Coq), with machine-checked proofs of its type soundness: progress and subject reduction.

> [!TIP]
> **Learn with Claude: `/walkthrough`.** If you use [Claude Code](https://claude.com/claude-code), type `/walkthrough` and Claude takes you through a proof one tactic at a time, showing the proof state before and after each step and explaining why it's there. In the [devcontainer](QUICKSTART.md#1-get-rocq), Claude moves your editor to each step, so you can see the same state in VS Code's **Rocq Goals** tab. To start:
>
> 1. Clone this repository, open it in VS Code and choose **Reopen in Container** (you need Docker and the [Dev Containers extension](https://marketplace.visualstudio.com/items?itemName=ms-vscode-remote.remote-containers)).
> 2. Open Claude: click the Claude button in VS Code (the Claude Code panel), or run `claude` in VS Code's terminal.
> 3. Type `/walkthrough` and Claude asks what you'd like to see, or name a result: `/walkthrough variance transitivity` is a short first proof, and `/walkthrough soundness` shows the outline of the main theorems.
>
> The [quick start](QUICKSTART.md#walkthrough) has the details.

VarJ is a core calculus for Java-like generics that combines the two ways mainstream languages let a generic type vary:

- **Definition-site variance**: a type parameter is declared covariant or contravariant once, where the class is defined. Scala writes `class Source[+X]` and `class Sink[-X]`; C# writes `out` and `in` on the type parameters of interfaces and delegates, as in `IEnumerable<out T>` and `IComparer<in T>`.
- **Use-site variance**: each use of a type says how it varies. Java does this with wildcards, as in `List<? extends Number>`, which VarJ models as existential types.

Variance makes generic code more reusable: it adds subtyping between instantiations of a generic type, so existing code accepts more inputs. A method written for a `Source<Animal>` also accepts a `Source<Dog>` when `Source` is covariant, with no copy of the method and no cast. The extra subtyping is only useful if it is safe, and that is what the [soundness proof](#soundness) here establishes.

Java has only use-site variance and C# only definition-site variance. Scala and Kotlin have both: Scala's wildcard types (`List[_ <: Number]`) and Kotlin's type projections (`MutableList<out Number>`) are use-site variance. VarJ adds definition-site variance to Java's wildcards, and the soundness proof covers the two together. VarJ defines the combination precisely, with every rule written out, and this repository proves it sound in Rocq with definition-site variance, wildcards and wildcard capture all at once. VarJ was introduced in:

> [John Altidor](https://jgaltidor.github.io/), [Christoph Reichenbach](https://creichen.net/), and [Yannis Smaragdakis](https://yanniss.github.io/). [*Java Wildcards Meet Definition-Site Variance.*](https://doi.org/10.1007/978-3-642-31057-7_23) ECOOP 2012, LNCS 7313, pp. 509–534.

The author's dissertation expands that paper and proves VarJ sound by hand; the mechanization here follows that proof:

> John G. Altidor. [*Subtyping with Generics: A Unified Approach.*](https://jgaltidor.github.io/dissertation.pdf) PhD dissertation, University of Massachusetts Amherst, 2014. Outstanding Dissertation Award, UMass School of Computer Science, 2014.

VarJ builds on TameFJ (Cameron, Drossopoulou, and Ernst, [*A Model for Java with Wildcards*](https://doi.org/10.1007/978-3-540-70592-5_2), ECOOP 2008). Type variables are encoded with **de Bruijn indices** and parallel substitution: an existential type binds a whole group of variables at once.

To see what VarJ supports, read [What VarJ covers](docs/example.md): a short Java program that uses definition-site variance, wildcards and wildcard capture. [The Box example](examples/README.md) checks a smaller one in Rocq: a call that is safe but that Java rejects.

## Soundness

The development defines the full language (syntax, variance, subtyping, well-formedness, typing and reduction) and proves type soundness:

- **Progress** (`progress_holds` in `theories/Soundness.v`): a well-typed closed expression is a value or takes a step.
- **Subject reduction** (`subject_reduction_holds`): reduction preserves a closed expression's type.
- **Type soundness** (`type_soundness`), which follows from the two: a well-typed closed expression never gets stuck, however many steps it takes.

The theorems cover all of VarJ: definition-site variance, Java wildcards and wildcard capture.

The part of the proof that is about variance shows that the subtyping variance allows is safe: a subtype supports every operation its supertype supports, which in VarJ means reading a field, calling a method and being passed as an argument ([Figure 7.1](https://jgaltidor.github.io/dissertation.pdf#page=103) in Chapter 7 of the dissertation, page 103 of the PDF, printed page 88). [The variance soundness argument](docs/references.md#dissertation-chapter-7-variance-soundness) explains it and names the lemmas that prove it, `sd_ftype` and `sd_mtype`, from subtype lifting (`lift_ok`).

The theorems hold for every well-formed class table, that is, every program whose classes type check, and nothing is `Admitted`. [What the theorems assume](#what-the-theorems-assume) explains how Rocq states this, and how `make check` and `make example` confirm it.

### Check the proof yourself

From the repository's folder, run

```sh
./verify.sh
```

It builds every file from scratch in a temporary copy, checks that no lemma relies on an assumption other than `CT` (`make check`; [why `CT`](#what-the-theorems-assume)), checks the theorems for the example class table (`make example`), and re-checks the compiled proofs with `rocqchk`, Rocq's standalone proof checker, which must report `CT` as the only axiom. It needs either Rocq 9.2, as in the [devcontainer](QUICKSTART.md#1-get-rocq) or a native install (see the [quick start guide](QUICKSTART.md)), or just Docker, in which case it runs in the official `rocq/rocq-prover:9.2` image. Natively it takes under a minute; with Docker on Apple Silicon, where the image runs under emulation, it can take several. It ends with:

```
Checked 418 lemmas; assumptions used: CT
Example examples/box: CT_ok holds, and 7 results use no assumptions
rocqchk re-checked 22 files; only axiom: CT

verify: VarJ's soundness proof checks out: progress_holds,
        subject_reduction_holds and type_soundness are proved for every
        well-formed class table; the class table CT is the only axiom.
```

## Documentation

- [Quick start](QUICKSTART.md): set up, build, and take a tour of the files.
- [What VarJ covers](docs/example.md): a short Java program that uses each feature the soundness proof covers.
- [What mechanizing VarJ found](docs/findings.md): what was wrong in the paper proofs, how the encoding differs from the papers, and lessons learned. Start here if you know the papers.
- [Related formalizations](docs/related.md): other mechanizations of Featherweight Java, and other work on wildcards and variance.
- [Stepping through the proofs](docs/stepping-through-proofs.md): how to read a tactic proof in an editor.
- [Reading the encoding](docs/encoding.md): how Java types and the paper's notation look in the proof states.
- Reference pages:
  - [VarJ's rules in Rocq](docs/rules.md): each paper rule next to its Rocq definition, and every deviation.
  - [References for the soundness proof](docs/references.md): the papers, each paper lemma's Rocq counterpart, and the gaps in detail.
  - [Roadmap](docs/roadmap.md): how each part was proved, and practical notes on working on the proofs.
- [Changelog](CHANGELOG.md): what changed in each release.

## Building

New here? Start with the [quick start guide](QUICKSTART.md).

You need Rocq 9.2 or later.

**The easiest way: VS Code's devcontainer.** The repository includes a [devcontainer](.devcontainer/) with everything installed: Rocq 9.2, the VsRocq extension for stepping through proofs, and Claude Code. With Docker and VS Code's [Dev Containers extension](https://marketplace.visualstudio.com/items?itemName=ms-vscode-remote.remote-containers), open the repository folder and choose **Reopen in Container**. The first build takes a few minutes, longer on Apple Silicon; after that, the proofs are built each time VS Code connects, ready to step through. [Quick start, step 1](QUICKSTART.md#1-get-rocq) has the details, and [Stepping through the proofs](docs/stepping-through-proofs.md) explains the editor, in the devcontainer or not.

Without a devcontainer, Docker alone works:

```sh
docker run --rm --platform linux/amd64 -v "$PWD":/w -w /w rocq/rocq-prover:9.2 make
```

With Rocq installed locally:

```sh
make                     # build everything
make theories/Typing.vo  # build one file and its dependencies
make check               # build, then fail if any lemma depends on an assumption other than CT
make example             # check that the theorems hold for an example class table
make example-edit        # build that example where an editor can open it (examples/README.md)
make verify              # check, example, then re-check the compiled proofs with rocqchk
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
| `TypingSubst.v` | Substitution preserves typing |
| `LookupFacts.v`, `MatchFacts.v` | Lookup under subtyping (subtype lifting) and the uniqueness of match |
| `Inversion.v`, `Closing.v`, `MethodBody.v`, `InvkFacts.v` | Inversion, closing a method call's output context, method bodies, and calls on values |
| `Soundness.v` | Progress, subject reduction and type soundness |

`examples/` holds the example class table that `make example` checks, and `trial/debruijn/` the trial that chose the encoding.

## What the theorems assume

The class table is a parameter, as in Featherweight Java: the theorems hold for every well-formed class table. A class table is well formed when every class in it type checks (its fields, methods and variance annotations) and, as in FJ, `Object` isn't redeclared, the class hierarchy has no cycles, and no class declares a field twice, redeclares an inherited field or declares two methods with the same name; a Java compiler rejects all of these. They're stated for an arbitrary class table `CT` and require only that it is well formed (`CT_ok`); since the proofs can't look inside `CT`, they apply to any table that satisfies `CT_ok`. In Rocq, the arbitrary table is declared with `Parameter CT`, which makes it the development's one axiom. Nothing is `Admitted`, and `make check` confirms that no lemma depends on anything else. As a sanity check that `CT_ok` isn't too strict for real classes to satisfy (which would make the theorems hold only for an empty table), `make example` plugs in a [small class table](examples/README.md) that has a covariant class, an invariant one and a method with a wildcard in its parameter type, proves it well formed, and checks that the theorems then hold with no axioms at all. It also types and runs a call that needs both kinds of variance.

## What mechanizing VarJ found

The proofs follow the hand proofs in TameFJ's soundness appendix and Appendix B of the dissertation. Along the way, the mechanization found problems in those proofs, and a few of VarJ's rules are adjusted here. This shows the value of mechanizing a calculus even when detailed hand proofs exist. [What mechanizing VarJ found](docs/findings.md) describes the problems, the adjustments and the lessons learned.

## History

A first encoding, with the locally nameless representation (Aydemir et al., *Engineering Formal Metatheory*, POPL 2008), was written for Coq 8.4 between 2013 and 2015 and stopped before the soundness proof; its last Coq 8.4 version is commit `6f11afb`. In 2026 it was ported to Rocq 9.2 and then replaced by the present development, which proves soundness. The last commit with the old files (`VarJ_*.v`) is `594931d`.

## Credits

The VarJ encoding is by [John Altidor](https://jgaltidor.github.io/). The first encoding's early versions used `Atom.v` (Arthur Charguéraud and Brian Aydemir) and `Metatheory.v` (Bruno De Fraine's Cast-Free Featherweight Java development) for names and environments.

## License

Released under the MIT License; see [LICENSE](LICENSE).
