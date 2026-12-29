# What mechanizing VarJ found

This page gives an overview of what turned up while proving VarJ sound in Rocq. It covers what was wrong or missing in the published proofs, how the Rocq rules differ from the paper's, and what we learned about mechanizing a calculus like this one. It's meant to be read straight through. For a short Java program that uses each feature the proof covers (definition-site variance, wildcards and wildcard capture), see [What VarJ covers](example.md). The details are on other pages:

- [`rules.md`](rules.md) pairs each paper rule with its Rocq definition and lists every **deviation** (numbered 1–11).
- [`references.md`](references.md) maps each paper lemma to its Rocq proof and describes every **gap** in the paper proofs (numbered 1–8), with counterexamples.
- [`roadmap.md`](roadmap.md) says how each part of the proof was done and lists Rocq pitfalls.

## In short

- **Progress and subject reduction hold** for VarJ as encoded here, and so does type soundness, which follows from them. Nothing is admitted, and the only assumption is the class table.
- **Subject reduction is false for VarJ as published.** There are two independent counterexamples (gaps 7 and 8). Each is fixed by a small change to the rules: deviations 9 and 10.
- **Two lemmas in the hand proofs are false as stated**: TameFJ's Lemma 21 (substitution preserves typing; gap 5) and the dissertation's Lemma 26 (gap 7). A third, TameFJ's Lemma 3, fails because of one entry in the variance transform table (gap 6, deviation 8).
- The rest are small: assumptions the papers leave implicit, a typo, and a cited lemma that was never proved.
- **TameFJ's soundness result is unaffected.** Two of the problems are in TameFJ's proof, and neither breaks its theorems. The rest come from what VarJ adds; see [which paper each gap is in](#which-paper-each-gap-is-in).
- **Mechanizing paid off.** Even detailed hand proofs left these gaps; Rocq checks every step and lets a reader step through each proof. See [lessons learned](#lessons-learned).

## Where the published proofs go wrong

### Subject reduction fails, twice

Both failures involve method calls whose type arguments are inferred (Java's wildcard capture, `Match` in the rules). Typing infers type arguments when it checks the call, and R-Invk infers them again when the call runs. Subject reduction needs the two choices to agree. In TameFJ they do, because its `match` relates a class to its superclasses, which never changes type arguments. VarJ adds variance, so `match` can relate `C<A>` to `C<T>` for many different `T`. Then the two choices can differ.

- **Gap 7: invariance that isn't.** Sift is meant to infer a type variable only where it is fixed, which the paper checks as var(Y; U) = o. But variance combines positions with ⊓, and + ⊓ − = o, so a variable that occurs once covariantly and once contravariantly passes the check although nothing fixes it. With `class C<+X1, -X2>`, typing can infer Y = A for a `C<Y,Y>` parameter while R-Invk infers Y = B, and the reduct's type is not a subtype of the original. The dissertation's Lemma 26, which claims invariance fixes the instantiation, is false.
  - *Fix (deviation 9):* sift infers Y only if Y is a direct type argument at an invariant parameter of the argument's class (it is "pinned"). This restricts inference, not only capture: for an argument of type `List<List<String>>`, Java infers the type argument but VarJ needs it given explicitly ([Relaxing pinning](relaxing-pinning.md) compares the two).
- **Gap 8: ill-formed inferred types.** Since `match` fixes an inferred type only up to equivalence, R-Invk can pick a type that is equivalent to the intended one but not well formed (for example, an existential type whose hidden witness breaks a class's bound). The reduct mentioning that type has no type at all.
  - *Fix (deviation 10):* R-Invk requires its type arguments to be well formed. Progress must then show that a well-formed choice exists, and pinning provides one.

In neither case does execution get stuck: values carry their runtime types. The theorem fails, not the language.

### Lemmas that are false as stated

- **Gap 5: substitution preserves typing (TameFJ Lemma 21).** Substituting a type for a type variable X can turn an argument's type ∃∅.X into an existential ∃Δ.N, and typing the call then opens Δ too. The substituted expression's output context grows, so the lemma's conclusion, which fixes the output context, doesn't hold. Renaming has no such problem, since it maps variables to variables. *Fix:* the Rocq lemma (`typing_subst`) lets the output context change, related to the old one by a substitution. Subject reduction only uses the case with an empty output context, which is unaffected.
- **Gap 6: the variance transform table.** The dissertation's table gives o ⊗ * = o, so a variable has variance o in `List<String>` even though it doesn't occur there. This makes substitution change other variables' variances, so substitution doesn't preserve sift (TameFJ's Lemma 3). It also makes W-Cls reject `class F<+X> { List<String> f; }`. *Fix (deviation 8):* o ⊗ * = *, so a variable that doesn't occur in a type has variance *.

### Smaller gaps

- **Assumptions left implicit (gap 4, deviations 3–5).** The well-formed class table (`CT_ok`) states what the papers assume: Object is not declared, the class hierarchy is acyclic, no class redeclares a field, and no class declares two methods with the same name. Sequences that a rule relates have matching lengths, such as type arguments and class parameters. The rule SD-X (X ≺: X) doesn't survive substitution, so ≺: relates only class types, and `match` handles a type variable on its own.
- **A cited lemma (gap 2).** Transitivity of ≺: (Diss Lemma 22) is cited but not proved. It is proved here (`sd_trans`).
- **A typo (gap 3).** It is now fixed in the dissertation.
- **`match` as a function (gap 1).** TameFJ's subject reduction proof treats `match` as a function without proving it. In VarJ, `match` is a function only up to equivalence, and with pinning that is proved (`matches_equiv`).

### Which paper each gap is in

Gaps 1 and 5 are in TameFJ's proof, and neither affects its theorems:

- **Gap 1.** TameFJ's subject reduction proof uses `match` as a function without proving it. In TameFJ it is one, since `match` only relates a class to its superclasses, so the step is missing but true. VarJ's variance is what makes it fail.
- **Gap 5.** TameFJ's Lemma 21 is false as stated in TameFJ too, since it doesn't depend on variance. Subject reduction uses only the case with an empty output context, which holds.

The others are in the dissertation's extension: gaps 2–4 in its lemmas, and gaps 6–8 in how VarJ's variance interacts with sift and `match`. Gap 6 breaks TameFJ's Lemma 3 only with VarJ's transform table, and gaps 7 and 8 need variant classes, which TameFJ doesn't have.

## How the encoding differs from the papers

Most differences come from representation and change nothing in substance. [`rules.md`](rules.md) has the complete list.

- **Type variables are de Bruijn indices**, with parallel substitution. An existential type binds a whole group of variables at once, and a context is a list of such groups. The papers' freshness side conditions disappear.
- **A range is checked as one group.** The paper adds a range's variables one at a time. Rocq checks each entry with that variable and the later ones masked, which amounts to the same check (deviation 1).
- **ub(⊥) = ⊥**, which W-Rng needs but the paper doesn't define (deviation 2).
- **SE-Pack doesn't check that its witnesses are in scope** (deviation 11). This only adds subtyping derivations, and soundness is proved with them.
- **Lookup functions are relations**, so "undefined" means "no derivation".
- **Match chooses its instantiation per argument** (deviation 6) and **R-Invk's arguments are values with their runtime types** (deviation 7). Both are restatements.

Only deviations 8–10, and deviation 4's rule that a class doesn't declare two methods with the same name, change which programs type check or run. Deviations 8–10 each close one of the gaps above, and the next section shows them as rules.

## The three rule changes

Each rule is shown in the dissertation's notation, with the change **boxed**. The Rocq definitions are cited by name.

### The transform table (deviation 8, gap 6)

v ⊗ w is the variance of X in `C<E>` when C's parameter has variance v and E has variance w in X. One entry changes, the bottom-right one in the table below (`transform` in `theories/Variance.v`):

```math
\large
\begin{array}{c|cccc}
v \otimes w & w = + & w = - & w = * & w = o \\ \hline
v = + & + & - & * & o \\
v = - & - & + & * & o \\
v = * & * & * & * & * \\
v = o & o & o & \boxed{*} & o
\end{array}
```

The dissertation has o ⊗ * = o. With *, a variable that doesn't occur in a type has variance * in it.

### Sift (deviation 9, gap 7)

Sift picks the arguments from which a method's type arguments Ȳ are inferred. The paper's Sift-Add keeps the pair (R, U) when each Y that occurs in U is invariant in U:

```math
\large
\frac{\overline{Y} \cap \mathit{fv}(U) = \overline{X}
      \qquad \boxed{\mathit{var}(\overline{X}; U) = \overline{o}}
      \qquad \mathit{sift}(\overline{R}; \overline{U}; \overline{Y}) = (\overline{R'}; \overline{U'})}
     {\mathit{sift}((R, \overline{R}); (U, \overline{U}); \overline{Y}) = ((R, \overline{R'}); (U, \overline{U'}))}
\;\textsf{(Sift-Add, paper)}
```

The Rocq version keeps it when each such Y is *pinned*: a type argument of U's class, at a parameter the class declares invariant (`keep` and `pinned` in `theories/Typing.v`):

```math
\large
\frac{\overline{Y} \cap \mathit{fv}(U) = \overline{X}
      \qquad \boxed{\forall X \in \overline{X}.\ \exists k.\ U = \exists\Delta.C\texttt{<}\overline{T}\texttt{>},\ T_k = X,\ \mathit{VT}(C)_k = o}
      \qquad \mathit{sift}(\overline{R}; \overline{U}; \overline{Y}) = (\overline{R'}; \overline{U'})}
     {\mathit{sift}((R, \overline{R}); (U, \overline{U}); \overline{Y}) = ((R, \overline{R'}); (U, \overline{U'}))}
\;\textsf{(Sift-Add, Rocq)}
```

Sift-Skip changes the same way: it drops the pair when some X in it is not pinned. The difference shows with `class C<+X1, -X2>`: var(Y; `C<Y, Y>`) = + ⊓ − = o, so the paper keeps the pair, but Y is not pinned, so Rocq drops it.

### R-Invk (deviation 10, gap 8)

R-Invk calls a method on a value. It gains one premise: the type arguments T̄ it infers or is given must be well formed (`R_Invk` in `theories/Reduction.v`):

```math
\large
\frac{\begin{array}{c}
        v = \texttt{new}\ N(\overline{v'}) \qquad
        \overline{v = \texttt{new}\ N(\overline{v''})} \qquad
        \mathit{mbody}(m; N) = (\overline{x}).\, e_0 \\
        \mathit{mtype}(m; N) = \texttt{<}\overline{Y \to [B_L\text{-}B_U]}\texttt{>}\, \overline{U} \to U \\
        \mathit{sift}(\overline{N}; \overline{U}; \overline{Y}) = (\overline{N'}; \overline{U'}) \qquad
        \mathit{match}(\overline{N'}; \overline{U'}; \overline{P}; \overline{Y}; \overline{T}) \qquad
        \boxed{\emptyset \vdash \overline{T}\ \mathsf{OK}}
      \end{array}}
     {v.\texttt{<}\overline{P}\texttt{>}m(\overline{v}) \longrightarrow
      [\overline{v/x}, v/\texttt{this}, \overline{T/Y}]\, e_0}
\;\textsf{(R-Invk)}
```

Without the boxed premise, this is the paper's rule.

### Why the rules changed and not the syntax

Gaps 7 and 8 arise because type arguments are inferred twice, once by typing and again by R-Invk. Another way to avoid them might be an explicit expression for opening an existential type, so that a program names its captured type variables and passes them as type arguments. VarJ deliberately has no such expression, and neither does TameFJ. Both aim to give sound typing rules for a syntax as close to Java's as possible, and in Java wildcard capture is implicit. Existential types already stand in for wildcards; an open expression would take the calculus further from the programs it is meant to describe.

Deviations 9 and 10 therefore change only the rules. The cost is that some calls need explicit type arguments that Java would infer ([Relaxing pinning](relaxing-pinning.md)).

One syntactic change would bring VarJ closer to Java: making a range's upper bound a type T instead of a bound B, since Java has no upper bound of ⊥. We kept the paper's syntax: we don't expect the change to affect soundness, and it would touch most of the development.

## Lessons learned

**The main lesson is that mechanizing a calculus like VarJ pays off.** TameFJ's soundness appendix is a detailed hand proof, 55 pages long (pp. 25–79 of the full version), and the dissertation's Appendix B adds 33 more (pp. 178–210) for VarJ. Mechanizing them still found eight gaps that the hand proofs missed, two of which are counterexamples to subject reduction for VarJ as published ([above](#where-the-published-proofs-go-wrong)). A proof assistant keeps track of every detail, such as each side condition, each case and each assumption about the class table, which on paper are easy to pass over once they seem obvious. It also lets a reader step through a proof interactively and see what is known and what remains to be shown at each point ([Stepping through the proofs](stepping-through-proofs.md)), which a written proof leaves the reader to reconstruct.

There were two attempts. The first, in Coq between 2013 and 2015, used the locally nameless style and stopped before the soundness proof. Its notes and commit messages record what got in the way. The second, in 2026, is the development in `theories/`. It was written from scratch, with those lessons in mind.

### From the first attempt (2013–2015)

The first attempt's notes (`notes.txt`, in `archive/` until commit `dd6e750`) and code are the sources for this part.

**Bookkeeping for binders crowded out the proof.** An existential type binds a list of variables, so the locally nameless encoding had to open lists of types and lists of bounds with lists of fresh names, flatten a list of opened groups into one context, and keep class and method type variables apart. The notes weigh separate syntactic categories for the two, or fixed levels (class variables at level 0, method variables at level 1), and find levels awkward because of field types and existential types. Defining locally closed types was itself hard: one version was rejected by Coq's strict positivity check (commit `f71847e`). One note concludes that the encoding could be finished, but that the work would be mostly about auxiliary details and wasn't worth the time then. In the rewrite, a context is a list of groups. An existential's variables, a class's type parameters and a method's type parameters are each one group, and opening a group substitutes for all of its variables at once, with no fresh names.

**Names need care that indices don't.** The notes list a name clash with `this` and the need to know a method body's number of parameters in the right places. Class typing checked the class's variance conditions for one choice of fresh names, not for all of them (the cofinite style), so the variance facts weren't available after the class's type parameters were replaced by arbitrary types, which Lemma 18 needs (see [`references.md`](references.md#dissertation-chapter-7-variance-soundness)). In the rewrite, expression variables are positions, with `this` last, and type variables are indices, so there are no fresh names to choose.

**Judgments over lists need their own form.** The notes recommend defining judgments over lists ("wide" judgments) instead of premises like `forall x, In x xs -> ...`, which the first attempt did, with lemmas converting between the two. The rewrite goes further: each element's judgment is a premise of its own, indexed by position (`forall i x, nth_error xs i = Some x -> ...`), so Rocq's induction principle gives an induction hypothesis for it. A premise like `exists U, ... /\ typing ...` gets none.

**Lists over length-indexed vectors.** One early snapshot used `Vector.t` for type parameters and bounds. The notes conclude that it's easier to use lists and convert to a vector only where a length matters. The rewrite uses lists throughout, with arity premises where lengths must agree.

**Hint databases make automation unpredictable.** A lemma in the hint database sent `eauto` into a cycle and had to be removed (commit `0d66c53`). The rewrite uses no hint databases: each proof names the lemmas and constructors it uses. That is more to write, but a proof doesn't change when a hint is added elsewhere.

**Implicit assumptions stay hidden until a proof needs them.** The first encoding's class typing didn't rule out a class redeclaring an inherited field, which makes field lookup under subtyping (Diss Lemma 18) false. The rewrite's well-formed class table `CT_ok` states it, along with the other assumptions the papers leave implicit.

**Expect to start over.** The notes observe that the implementation would need to be rewritten to reflect what had been learned. The rewrite didn't reuse its code. It began with a small trial of the de Bruijn encoding (`trial/debruijn/`), which checked that renaming and substitution preserve subtyping, and renaming preserves typing, before the full development was written.

### From the rewrite (2026)

**Paper proofs hide their weakest steps in phrases.** "Similar to", "by Lemma 22" with Lemma 22 never proved, a rewrite that holds for every type except a bare variable: each was where a proof broke. In a proof assistant such a step simply doesn't go through, and asking what premise it is missing led to the counterexamples.

**Choose the binder representation to match the binders.** VarJ's existential types bind a *group* of variables at once, and de Bruijn indices with parallel substitution fit that directly. Parallel substitution also simplified proofs: subtype lifting, which the dissertation proves one variable at a time and then composes (Lemmas 16–17), is a single induction over all variables. The price is index arithmetic, and rules that add variables one at a time, such as W-Rng, have to be restated for a whole group.

**State the class table's assumptions as hypotheses.** Papers say "assume a well-formed class table" and use more than that. Making `CT_ok` explicit, and having each lemma take only the class-table facts its proof uses, showed exactly what the proofs need.

**Check what was really proved.** `make check` runs `Print Assumptions` on every lemma and fails on anything other than the class table, so an `Admitted` or a stray axiom can't hide in a dependency.

**Rocq has its own pitfalls.** The ones met here (an implicit type argument that prints the same but doesn't match, section hypotheses that become lemma arguments, `cbn` unfolding too much) are in [`roadmap.md`](roadmap.md#working-on-the-proofs).
