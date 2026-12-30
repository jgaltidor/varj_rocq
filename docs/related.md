# Related formalizations

This page compares this development with other formalizations of Featherweight Java (FJ), of Java's wildcards and of definition-site variance. It also explains why the known unsoundness in Java's wildcards doesn't arise in VarJ.

The list comes from a short search in December 2026, not a systematic survey. We read the papers and sources linked here in part and didn't rebuild the proofs. If something is missing or wrong, please [open an issue](https://github.com/jgaltidor/varj_rocq/issues).

## Machine-checked proofs

| Work | Proof assistant | What it covers |
|---|---|---|
| **This repository** | Rocq | Generic classes and methods, definition-site variance, wildcards as existential types, wildcard capture. No casts, assignment or `null`. [The Box example](../examples/README.md) is a checked program that needs both kinds of variance and capture. |
| [FeatherweightJava](https://www.isa-afp.org/entries/FeatherweightJava.html) (Foster and Vytiniotis, Archive of Formal Proofs) | Isabelle/HOL | FJ with casts |
| [Product Lines of Theorems](https://www.cs.purdue.edu/homes/bendy/papers/PLoTs/index.html) (Delaware, Cook and Batory, OOPSLA 2011) | Coq | FJ with any combination of casts, interfaces and generics, including Featherweight Generic Java; each combination's proof is assembled from the features' proofs |
| [Encoding Featherweight Java with Assignment and Immutability](https://doi.org/10.1145/2318202.2318206) (Mackay et al., FTfJP 2012; we read only the abstract) | Coq | FJ without casts, plus assignment and immutability |
| [coqfj](https://github.com/hephaestus-pl/coqfj) | Coq | FJ with casts. In the version we read (commit `83ae276`), one lemma that preservation uses (`dec_subtype`) is `Admitted`. |
| [featherweight-java](https://github.com/yokoyama-lab/featherweight-java) (Yokoyama Lab) | Rocq | FJ with casts, written for teaching, with an evaluator that runs programs |
| [Type Soundness for Dependent Object Types](https://doi.org/10.1145/2983990.2984008) (Rompf and Amin, OOPSLA 2016) | Coq | DOT, a core calculus for Scala, not an extension of FJ. Objects have type members with lower and upper bounds, which can model covariance and contravariance. |

Of the FJ developments, only this one covers variance, wildcards or capture. DOT is the closest in spirit: a type member with two bounds plays a role similar to a wildcard's, but DOT has no wildcards or capture conversion. We know of no other machine-checked soundness proof that covers wildcard capture, but our search was too short to say that none exists.

## Wildcards and variance on paper

These are the closest to VarJ in what they model. We found no machine-checked version of their proofs.

| Work | How it compares with VarJ |
|---|---|
| [Variance and Generalized Constraints for C# Generics](https://doi.org/10.1007/11785477_18) (Emir, Kennedy, Russo and Yu, ECOOP 2006) | Definition-site variance for C#, with a type safety proof for a featherweight calculus. VarJ's monotonicity judgment (`mono_t` in [`Variance.v`](../theories/Variance.v)) and its subtype lifting lemma (`lift_ok` in [`LookupFacts.v`](../theories/LookupFacts.v)) generalize ones from this paper. It has no wildcards; it does have generalized constraints (subtype assertions on classes and methods), which VarJ lacks. Section 10.2.3 of the [dissertation](https://jgaltidor.github.io/dissertation.pdf#page=163) is a first look at combining those with existential types. |
| [TameFJ](https://doi.org/10.1007/978-3-540-70592-5_2) (Cameron, Drossopoulou and Ernst, ECOOP 2008) | VarJ's starting point: wildcards as existential types, with capture. It has no definition-site variance. [`references.md`](references.md) maps its lemmas to this repository's. |
| [Wildcards Need Witness Protection](https://doi.org/10.1145/3563301) (Bierhoff, OOPSLA 2022) | Similar to TameFJ, but adds `null` and unpacks existential types with an explicit `let` instead of inferring the capture. It has no definition-site variance. |
| [FJ-TX](https://drops.dagstuhl.de/storage/00lipics/lipics-vol372-ecoop2026/html/LIPIcs.ECOOP.2026.26/LIPIcs.ECOOP.2026.26.html) (Stadelmeier, Plümicke and Thiemann, ECOOP 2026) | Has wildcards but leaves out capture conversion |

## Java's wildcards are unsound. Is VarJ?

No: `type_soundness` in [`Soundness.v`](../theories/Soundness.v) is proved for the calculus as encoded here. Java differs from it in two ways that the unsoundness depends on.

**What goes wrong in Java.** [Amin and Tate](https://doi.org/10.1145/2983990.2984004) (OOPSLA 2016) convert a value of any type `X` to any type `Y` without a cast. This is a variation on their example, in which `B` must be a subtype of `A`:

```java
import java.util.function.Function;

class Constrain<A, B extends A> {}

class Unsound {
  static <A, B extends A> Function<B, A> upcast(Constrain<A, B> c) {
    return b -> b;
  }

  static <X, Y> Y coerce(X x) {
    Constrain<Y, ? super X> c = null;
    return upcast(c).apply(x);
  }

  public static void main(String[] args) {
    String s = Unsound.<Integer, String>coerce(0);
  }
}
```

`javac` 21 compiles this without errors or warnings, even with `-Xlint:all`. Running it throws a `ClassCastException` in `main`, where the program has no cast.

The wildcard stands for some type `W` with `X <: W` (from `? super X`) and `W <: Y` (from the class's bound). Capturing it gives `X <: W <: Y`, so `x` can be used as a `Y`. For unrelated `X` and `Y`, no such `W` exists, and no `Constrain` object could have this type. But `null` has every type, so the type checker accepts evidence that doesn't exist. (Amin and Tate say they found their examples by looking for a step in DOT's soundness proof that fails with `null`.)

**What differs in VarJ.**

1. **There is no `null`.** Every value is a `new` expression. To give it an existential type, rule SE-Pack (`SE_Pack` in [`Subtyping.v`](../theories/Subtyping.v)) requires actual types within the bounds. The proof relies on this: `value_typing` in [`Inversion.v`](../theories/Inversion.v) recovers those types from any typed value. ⊥ is a subtype of everything (`SE_Bot`), but it's only a bound, never an expression's type.
2. **The wildcard above isn't well formed.** W-Rng (`W_Rng` in [`Wellform.v`](../theories/Wellform.v)) requires each variable's lower bound to be a subtype of its upper bound. Here that means `X <: Y`, which can't be derived for two unrelated type parameters. TameFJ has a similar rule.

**What VarJ gives up.** Java allows such wildcards, and Bierhoff calls them *subtype-asserting*. They're sound when a real object, and so a real `W`, is behind them. Bierhoff's calculus accepts them and instead restricts `null` to types known to have a witness. VarJ rejects them all.

**What this doesn't show.** The proof says nothing about VarJ with `null` added. The papers disagree about TameFJ, which has the same two properties: Amin and Tate say it isn't compatible with null pointers, while Bierhoff believes it could be proved sound with them, because of its rule on bounds. Settling this for VarJ would take a new proof. As Amin and Tate point out, a core calculus can leave out the very feature that breaks soundness, and a proof about it, machine-checked or not, can't show that.
