# Relaxing pinning: a proposal

This page is a design note, not a description of the current rules. It works out whether [deviation 9](rules.md#deviations-from-the-paper) (sift keeps an argument only if each method type variable in it is *pinned*) can be relaxed so that sift also infers `Y` from nested types such as `List<List<Y>>`, and what the proofs would need. Nothing here is mechanized yet.

**In short.** The relaxed rule below keeps subject reduction's argument: `matches_equiv` generalizes with one new, easy inversion lemma. Progress is the obstacle. R-Invk must choose a *well-formed* type argument (deviation 10), and with a nested pattern the only candidate can sit under an existential binder in the runtime argument's type. Choosing it then needs a lemma (E below) whose proof is open, and which may need F-bounds restricted. The options are at the end. **Decision (2026-12-20): keep the current rule** (option 1).

## The current rule

Sift keeps the pair (R, U), with U = ∃Δ.`C<`T̄`>`, when every method type variable Y that occurs in U is one of the Tₖ, at a parameter k that `C` declares invariant (`keep` and `pinned` in `theories/Typing.v`). One such occurrence is enough; Y may also occur elsewhere in U.

Two proofs use pinning:

- **Subject reduction** (`pin_equiv`, `matches_equiv` in `MatchFacts.v`). Typing and R-Invk each match R (or a ≺: subtype of it) against U. Both derivations reach class `C`, and `sd_common` gives one type W at position k that is invariantly related to both choices, θ₁(Y) and θ₂(Y). So θ₁(Y) ≡ W ≡ θ₂(Y).
- **Progress** (`static_pin`, `infer_wit` in `InvkFacts.v`). R-Invk needs a well-formed choice for Y. The runtime argument's class reaches `C` at type arguments W̄ that are well formed (`sd_wit`), and Wₖ ≡ the closed static choice. So Y := Wₖ works.

## The relaxed rule

Call a position in U = ∃Δ.`C<`T̄`>` *invariant* if it is reached from the top by a chain of type arguments, each at an invariant parameter of its class, whose intermediate types have no binders (∃∅.`D<`…`>`). For example, Y is at an invariant position in `C<D<Y>>` when `C` and `D` are both invariant in that parameter.

> **Sift (relaxed).** Keep (R, U) when every method type variable that occurs in U occurs at some invariant position of U.

Intermediate types must have no binders. Matching only instantiates U's own top-level group Δ (Match's T̄′), so a binder deeper in U would leave the variable it binds uninstantiated.

In Rocq, `pinned j U` becomes a recursive check along invariant arguments. `keep`, `keep_subst`, `keep_ren`, `pinned_subst_up`, `pinned_ren` and `pinned_fixes` keep their statements, with proofs by induction on the path. Substitution for the class's or receiver's variables (`up n σ`) doesn't change the path, since the path lies in the declared type S and σ leaves the method's variables alone.

## Subject reduction: feasible

`pin_equiv` generalizes by induction on the path. At the top, `sd_common` gives W with W ≡ σ₁(`D<`…Y…`>`) and W ≡ σ₂(`D<`…Y…`>`), both at the top level of `D`'s argument. These types have no binders, so the step down needs:

> **Lemma B.** If ∅ ⊢ ∃∅.`D<`Ā`>` <: ∃∅.`D<`B̄`>` and `D` is invariant at m, then Aₘ ≡ Bₘ.

*Proof sketch.* `st_value` with an empty target group (its `ubok []` premise holds trivially) gives `sdq [] (D, Ā) (D, B̄)`: either Ā = B̄, and there's nothing to prove, or `sd [] (D, Ā) (D, B̄)`. SD-Super can't conclude that, since it requires different source and target classes. So the derivation is SD-Var, whose premise at m is `vsub [] Inv Aₘ Bₘ`.

With Lemma B, induction on the path gives θ₁(Y) ≡ θ₂(Y), which is what `matches_equiv` needs. The rest of subject reduction goes through `matches_equiv` and is unchanged.

## Progress: open

`infer_wit` must produce a well-formed closed T with T ≡ T₁, the closed static choice for Y. With the relaxed rule, `sd_wit` gives a well-formed Wₖ at the top of the path, but now Wₖ ≡ ∃∅.`D<`…T₁…`>`, not Wₖ ≡ T₁. The witness has to be taken from inside Wₖ:

- If Wₖ has no binders, Wₖ = ∃∅.`D<`Ā′`>`, then A′ₘ is a component of a closed well-formed type, so it is well formed, and A′ₘ ≡ T₁ by Lemma B. Recurse down the path.
- If Wₖ = ∃Δ′.`D<`Ā′`>` with Δ′ nonempty, it can still be equivalent to a type without binders. For example, ∃Z→[A-A].`D<Z>` ≡ ∃∅.`D<A>`: SE-Pack gives ⊒ with witness A, and SE-SD (Z ≡ A under Z's bounds) followed by SE-Pack with an empty group gives ⊑. Now A′ₘ = Z is a bound variable, not a closed type.

So progress needs:

> **Lemma E.** If ∅ ⊢ ∃Δ′.`D<`Ā′`>` OK, ∃Δ′.`D<`Ā′`>` ≡ ∃∅.`D<`Ā`>`, and `D` is invariant at m, then some T with ∅ ⊢ T OK has T ≡ Aₘ.

In the example, T := A works: Z's bound is well formed and doesn't mention Z. In general, the variable's bounds may mention Δ′ itself (VarJ's bounds are F-bounded), and replacing a variable by its bound need not reach a closed type. The witnesses that `st_value` and `se_sd` provide don't help either: they come from SE-Pack derivations, and nothing makes them well formed. That is exactly how gap 8 arises. A proof of Lemma E would have to show that a variable forced to be equivalent to a closed type is equivalent to a closed *well-formed* type built from the bounds. No counterexample is known, and no proof either.

Such a Wₖ can occur at run time. Both `new` and superclass declarations accept existential type arguments: `new C<`∃Z→[A-A].`D<Z>>(`…`)` is well typed, and so is `class K extends C<`∃Z→[A-A].`D<Z>>`.

## Options

1. **Keep the current rule** (chosen). For an argument of type `List<List<String>>`, an explicit type argument `<String>` does the job. The relaxation matters only when the type to infer can't be written: a variable opened from an argument's type that sits nested in it. Java accepts one such program that VarJ rejects. With `<A> List<List<A>> wrap(List<A> l)`, `<B> void foo(List<List<B>> x)` and `l : List<?>`, `javac` accepts `foo(wrap(l))`: it captures `l`'s wildcard once, and the captured variable flows through both calls. In VarJ, `wrap(l)` must be packed to ∃X.`List<List<X>>` before it can be an argument (T-Invk types arguments with no open groups), and then `B` sits only under `List<List<`·`>>`, so sift drops the pair and `B` must be given explicitly, which X can't be. The program is still expressible with a helper method that pins the captured variable at the top level, the usual capture-helper idiom: `<Z> void fooWrap(List<Z> l) { foo<Z>(wrap<Z>(l)); }`, called as `fooWrap(l)`. Arguments whose types have nested wildcards, such as `List<List<?>>` passed to `foo`, are rejected by Java too, so the relaxation adds no inference that Java has for those.
2. **Relax sift and prove Lemma E.** This is research: first look for a counterexample with F-bounded ranges, then try a proof by induction on the equivalence derivation, or by normalizing degenerate binders (variables whose bounds force a single type up to ≡). Lemma E might hold only for ranges that aren't F-bounded.
3. **Relax sift and forbid binders where the path needs them.** Require that type arguments of `new` and of superclass declarations have no existential type with binders at an invariant position. With that, every Wₖ along a path is binder-free and the first case above always applies. The restriction rejects programs that Java accepts, such as `new ArrayList<List<?>>()` (`List<?>` is an existential type at an invariant position of `ArrayList`). Whether it can be narrowed to only what a method pattern actually descends into would need checking.

If option 2 or 3 is chosen, it becomes a change to deviation 9 in `rules.md`, with an update to `findings.md`'s description of the rule.
