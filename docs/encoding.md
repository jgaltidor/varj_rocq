# Reading the encoding

This page helps you read the proof states in `theories/`. It shows how Java types and the papers' notation look in Rocq. The papers are John Altidor's dissertation, [*Subtyping with Generics: A Unified Approach*](https://jgaltidor.github.io/dissertation.pdf), which defines VarJ and proves it sound by hand, and the paper on TameFJ, the calculus it builds on: [*A Model for Java with Wildcards*](https://ncameron.org/papers/cameron_ecoop08_full.pdf). You don't need to have read either.

You need only the parts that appear in the proof you're reading.

The examples use the classes of [the Box example](../examples/README.md): `Dog` extends `Animal`, `Cell<X>` is invariant and `Box<+X>` is covariant. The example gives classes these names; elsewhere a class is a number or a variable such as `C`, and `Object` is 0.

## Types

| Java | Paper | Rocq |
|---|---|---|
| `Dog` | `∃∅.Dog` | `TEx [] Dog []` (called `dogT` below) |
| `Cell<Dog>` | `∃∅.Cell<Dog>` | `TEx [] Cell [dogT]` |
| `Cell<? extends Animal>` | `∃X→[⊥-Animal].Cell<X>` | `TEx [(None, Some animalT)] Cell [TVar 0]` |
| `Cell<? super Dog>` | `∃X→[Dog-Object].Cell<X>` | `TEx [(Some dogT, Some objectT)] Cell [TVar 0]` |
| a type variable `X` | `∃∅.X` | `TVar x`, where `x` is a number |

- **`TEx D C Ts` is `∃D.C<Ts>`.** `D` has one entry for each wildcard, and is `[]` when there are none. `Ts` are the type arguments.
- **An entry of `D` is a pair of bounds**, lower then upper. The variable's name isn't stored.
- **A variable is a number that says where it's bound** (a de Bruijn index). Inside `TEx D C Ts`, `TVar 0` is `D`'s first variable, `TVar 1` its second, and so on. Numbers from `length D` up refer to variables bound further out.
- **A class type without the ∃** (the paper's N) is a pair: `Cell<Dog>` is `(Cell, [dogT])`.

## Bounds: `None` and `Some`

A bound is either a type or ⊥. ⊥ isn't a type, so Rocq uses an option: `None` is ⊥, and `Some T` is the type T.

Subtyping compares bounds, so types in it are wrapped in `Some`, even when ⊥ isn't involved: `st G (Some dogT) (Some animalT)` is just Dog <: Animal.

## Judgments

`G` is the context of type variables (the paper's Δ): a list of groups, innermost first, each a list of bounds like `D`.

| Rocq | Paper | Read it as |
|---|---|---|
| `st G (Some T) (Some U)` | Δ ⊢ T <: U | T is a subtype of U |
| `se G (Some T) (Some U)` | Δ ⊢ T ⊏: U | subtyping of existential types; here a wildcard can hide a type, as in `Cell<Dog>` ⊏: `Cell<? extends Animal>` |
| `sd G (C, Ts) (D, Us)` | `Δ ⊢ C<Ts> ≺: D<Us>` | subtyping of class types, by inheritance and definition-site variance |
| `vsub G v T U` | Δ ⊢ v(T, U) | T and U are related as variance `v` requires; `Co`, `Contra`, `Inv` and `Bi` are +, −, o and * |
| `ok_t G T` | Δ ⊢ T ok | T is well formed |
| `typing G Γ e T Ds` | Δ; Γ ⊢ e : T \| Δ' | `e` has type T; `Ds` lists the groups of variables that typing `e` opened, which T may mention |
| `ftype f (C, Ts) T` | `ftype(f; C<Ts>) = T` | field `f` of `C<Ts>` has type T |
| `step e e'` | e ↦ e' | `e` reduces to `e'` in one step |

`Ds` is where wildcard capture shows up. If `c` has type `Cell<? extends Animal>`, then `c.get()` has type `TVar 0` with `Ds` = `[[(None, Some animalT)]]`: some unknown type X, with X <: Animal.

A lookup such as `ftype` is a relation, not a function. "The field isn't defined" means that no `T` satisfies it.

## Lists: "for each i"

The papers write T̄ for T₁, …, Tₙ. Rocq uses a list and names each position, so a premise about each element looks like this:

```coq
forall i T, nth_error Ts i = Some T -> ok_t G T
```

`nth_error Ts i = Some T` says that element `i` of `Ts` is T, counting from 0, so the line says that every type in `Ts` is well formed. This `Some` has nothing to do with bounds: `nth_error` returns `None` when the list has no element `i`.

## Example: a first goal

`inv_field` in [`Inversion.v`](../theories/Inversion.v) says what must hold when a field access `e.f` is well typed. Its goal (without some type annotations) is:

```coq
typing G Γ (EField e f) T Ds ->
exists D C Ts T0,
  typing G Γ e (TEx D C Ts) [] /\
  ftype f (C, Ts) T0 /\
  subsumes G [D] T0 Ds T
```

If `e.f` has type T, then:

1. `e` has a class type `∃D.C<Ts>`. The `[]` says that no opened variables are left over.
2. `f` has type T0 in `C<Ts>`.
3. T is T0, or a supertype of it that no longer mentions the variables of `D`, which reading the field opened. (`subsumes` is defined just above the lemma.)

## More

- Substitution, shifting and the rest of the list notation: [the notation tables](references.md#notation-paper-to-rocq), which cover every symbol in both papers.
- Each rule, and where it differs from the paper's: [`rules.md`](rules.md).
