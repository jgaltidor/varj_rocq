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

### What VarJ covers

VarJ contains all of TameFJ, so the soundness proof covers Java wildcards (`? extends`, `? super`, `?`), wildcard capture, and type and method type parameters with bounds, plus definition-site variance on top. The program below uses each of them. It's Java with VarJ's variance annotations (`+X`, `-X`), written in VarJ's Featherweight Java style: fields are immutable (so `set` returns a new `Cell`), each class implicitly has a constructor that takes all its fields in order, and a method body is a single `return`. It is an illustration, not a program checked in Rocq.

```java
class Animal extends Object { }
class Dog extends Animal { }

// Definition-site variance. A Source only hands out Xs, so it is declared
// covariant (+): Source<Dog> <: Source<Animal>.
class Source<+X extends Object> extends Object {
  X item;
  X get() { return this.item; }
}

// A Sink only takes Xs in, so it is contravariant (-): Sink<Animal> <: Sink<Dog>.
class Sink<-X extends Object> extends Object {
  Object put(X x) { return x; }
}

// A Cell both reads and writes X, so it can only be invariant.
class Cell<X extends Object> extends Object {
  X val;
  X get() { return this.val; }
  Cell<X> set(X v) { return new Cell<X>(v); }
}

class Client extends Object {
  // Definition-site variance at work: no wildcards needed.
  Animal fromSource(Source<Animal> s) { return s.get(); }
  Animal fromDogs(Source<Dog> s) { return this.fromSource(s); }
  Object feedDog(Sink<Dog> k, Dog d) { return k.put(d); }
  Object feedAnimals(Sink<Animal> k, Dog d) { return this.feedDog(k, d); }

  // Use-site variance: wildcards are existential types, so
  // Cell<? extends Animal> is ∃X→[⊥-Animal].Cell<X>, and Cell<? super Dog> is ∃X→[Dog-Object].Cell<X>.
  Animal read(Cell<? extends Animal> c) { return c.get(); }
  Cell<? super Dog> write(Cell<? super Dog> c, Dog d) { return c.set(d); }

  // Wildcard capture: calling copy on a Cell<?> infers Y as the Cell's hidden element type.
  <Y extends Object> Cell<Y> copy(Cell<Y> c) { return new Cell<Y>(c.get()); }
  Cell<?> copyAny(Cell<?> c) { return this.copy(c); }

  // The two kinds combine: Cell<? extends Dog> <: Cell<? extends Animal> by a wildcard,
  // and Source's covariance lifts that through Source<...>.
  Source<Cell<? extends Animal>> widen(Source<Cell<? extends Dog>> s) { return s; }
}
```

In VarJ's formal syntax a call writes its type arguments explicitly, and an inferred one, as in `this.copy(c)`, is written ★. [VarJ's rules in Rocq](docs/rules.md) gives each rule's Rocq definition. One change there affects what can be captured: a method type variable is inferred only where it is a direct type argument at an invariant position, like `Y` in `Cell<Y>` above ([deviation 9](docs/rules.md#deviations-from-the-paper)).

## Status

The development defines the full language (syntax, variance, subtyping, well-formedness, typing and reduction) and proves type soundness:

- **Progress** (`progress_holds` in `theories/Soundness.v`): a well-typed closed expression is a value or takes a step.
- **Subject reduction** (`subject_reduction_holds`): reduction preserves a closed expression's type.

Both assume only the class table `CT`, which `CT_ok` says is well formed; nothing is `Admitted`. `make check` verifies this for every lemma.

The proofs follow the hand proofs in TameFJ's soundness appendix and Appendix B of the author's dissertation. Along the way, the mechanization found problems in those proofs, and a few of VarJ's rules are adjusted here. [What mechanizing VarJ found](docs/findings.md) describes them.

## Documentation

- [Quick start](QUICKSTART.md): set up, build, and take a tour of the files.
- [What mechanizing VarJ found](docs/findings.md): what was wrong in the paper proofs, how the encoding differs from the papers, and lessons learned. Start here if you know the papers.
- [Stepping through the proofs](docs/stepping-through-proofs.md): how to read a tactic proof in an editor.
- Reference pages:
  - [VarJ's rules in Rocq](docs/rules.md): each paper rule next to its Rocq definition, and every deviation.
  - [References for the soundness proof](docs/references.md): the papers, each paper lemma's Rocq counterpart, and the gaps in detail.
  - [Roadmap](docs/roadmap.md): how each part was proved, and practical notes on working on the proofs.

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
