(** * The soundness theorems (Appendix B of the dissertation)

    Stated here, not yet proved.  They are [Definition]s of propositions,
    so that nothing in the development is [Admitted].  As R-Invk stands,
    [subject_reduction] is false: R-Invk can infer ill-formed type
    arguments (gap 8 in [docs/references.md]). *)

From VarJ Require Import Syntax Typing Reduction.

(** Theorem (Progress).  If ∅; ∅ ⊢ e : T | Δ, then e ↦ e' or e is a value. *)
Definition progress : Prop :=
  CT_ok -> forall e T Ds, typing nil nil e T Ds -> value e \/ exists e', step e e'.

(** Theorem (Subject Reduction).  If ∅; ∅ ⊢ e : T | ∅ and e ↦ e', then
    ∅; ∅ ⊢ e' : T | ∅. *)
Definition subject_reduction : Prop :=
  CT_ok -> forall e e' T, typing nil nil e T nil -> step e e' -> typing nil nil e' T nil.
