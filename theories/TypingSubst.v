(** * Substitution preserves typing (TameFJ Lemma 21, restated)

    Stated here, not yet proved.

    TameFJ's Lemma 21 says that substituting types for variables gives a
    derivation with the substituted type and output context.  That is false
    (gap 5 in [docs/references.md]): an argument of a method call may have
    type ∃∅.X, and substituting ∃Δ'.N for X gives the argument a group Δ'
    that T-Invk then opens, so the output context grows.

    The restated lemma lets the output context change.  Typing [e] with [σ]
    applied gives some type [T'] and output [Ds'], and a substitution [τ]
    from the old output's scope [Ds ++ G] to the new one's [Ds' ++ G'] that
    agrees with [σ] on [G], keeps variables within their bounds, and makes
    [T'] a subtype of [τ T].  Derivations with an empty output context end
    in T-Var, T-New or T-Subs, which substitution preserves exactly: for
    them [T'] is [σ T] itself.  That is the case subject reduction uses,
    since method bodies are typed with an empty output context. *)

From Stdlib Require Import List.
Import ListNotations.
From VarJ Require Import Syntax Subtyping SubtypingFacts Wellform UBound Typing.

Definition typing_subst : Prop :=
  forall G Γ e T Ds, typing G Γ e T Ds ->
  forall G' σ,
    smorph G G' σ ->
    (forall x, lookup G x <> None -> ok_t G' (σ x)) ->
    ok_G G' ->
    exists T' Ds' τ,
      typing G' (map (subst σ) Γ) (etsubst σ e) T' Ds' /\
      (ok_ctx G Ds -> ok_ctx G' Ds') /\
      smorph (Ds ++ G) (Ds' ++ G') τ /\
      (forall x, τ (size Ds + x) = ren (shift (size Ds')) (σ x)) /\
      st (Ds' ++ G') (Some T') (Some (subst τ T)) /\
      (Ds = [] -> Ds' = [] /\ T' = subst σ T).
