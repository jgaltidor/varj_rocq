(** * ub refines subtyping (TameFJ Lemma 17)

    If Δ ⊢ T <: T' and ⊢ Δ ok, then Δ ⊢ ub_Δ(T) ⊏: ub_Δ(T').  [ubound] is a
    relation, so the lemma is stated backward: given ub(T'), it finds
    ub(T).  That form needs no proof that every intermediate type of a
    derivation has an upper bound. *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Subtyping SubtypingFacts Wellform WellformFacts.

Lemma ubound_fun G B L1 : ubound G B L1 -> forall L2, ubound G B L2 -> L1 = L2.
Proof.
  induction 1 as [G x l u B Hx _ IH | G D C Ts | G]; intros L2 H2; inversion H2; subst; auto.
  apply IH; congruence.
Qed.

(** ⊢ Δ ok: every group is well formed in the context after it. *)
Definition ok_G (G : ctx) : Prop := ok_ctx [] G.

Section Facts.

Hypothesis Hsc : super_closed.

(** In a well-formed context, each variable's bounds have upper bounds that
    are related by ⊏: (W-Rng's premise, moved into the whole context). *)
Lemma ok_G_lookup G x l u :
  ok_G G -> lookup G x = Some (l, u) ->
  exists L U, ubound G l L /\ ubound G u U /\ se G L U.
Proof.
  unfold ok_G; revert x l u; induction G as [|D G IH]; intros x l u HG Hx; [discriminate|].
  destruct HG as [HG HD]; rewrite app_nil_r in HD.
  destruct (lt_dec x (length D)) as [Hlt|Hge].
  - rewrite lookup_here in Hx by auto.
    inversion HD as [G0 D0 _ _ Hub _]; subst; eauto.
  - replace x with (length D + (x - length D)) in Hx by lia.
    rewrite lookup_there in Hx.
    destruct (lookup G (x - length D)) as [[l0 u0]|] eqn:Hy; [|discriminate].
    simpl in Hx; injection Hx as <- <-.
    destruct (IH _ _ _ HG Hy) as [L [U [HL [HU Hse]]]].
    exists (bmap (ren (shift (length D))) L), (bmap (ren (shift (length D))) U).
    repeat split; try (eapply ubound_ren; eauto using rmorph_shift).
    exact (proj1 (proj2 (proj2 (sub_ren Hsc))) _ _ _ Hse _ _ (rmorph_shift D G)).
Qed.

Lemma ubound_se G B B' : se G B B' ->
  forall L', ubound G B' L' -> exists L, ubound G B L /\ se G L L'.
Proof.
  induction 1 as [G D C Ts C' Us Hsd | G B | G B1 B2 B3 _ IH1 _ IH2 | G B
                 | G D D' C Us Ts Hlen Hl Hu]; intros L' HL'.
  - inversion HL'; subst; exists (Some (TEx D C Ts)); split; [apply UB_Ex|apply SE_SD; auto].
  - exists L'; split; [auto|apply SE_Refl].
  - destruct (IH2 _ HL') as [L2 [H2 S2]]; destruct (IH1 _ H2) as [L1 [H1 S1]].
    exists L1; split; [auto|eapply SE_Tran; eauto].
  - exists None; split; [apply UB_Bot|apply SE_Bot].
  - inversion HL'; subst; eexists; split; [apply UB_Ex|apply SE_Pack; auto].
Qed.

Lemma ubound_st G B B' : st G B B' -> ok_G G ->
  forall L', ubound G B' L' -> exists L, ubound G B L /\ se G L L'.
Proof.
  induction 1 as [G B B' Hse | G B1 B2 B3 _ IH1 _ IH2 | G x l u Hx | G x l u Hx];
    intros HG L' HL'.
  - eapply ubound_se; eauto.
  - destruct (IH2 HG _ HL') as [L2 [H2 S2]]; destruct (IH1 HG _ H2) as [L1 [H1 S1]].
    exists L1; split; [auto|eapply SE_Tran; eauto].
  - (* ST_LBound: ub(B_L) ⊏: ub(B_U) = ub(X), by W-Rng *)
    inversion HL' as [G0 x0 l0 u0 B0 Hx0 Hu| |]; subst.
    rewrite Hx in Hx0; injection Hx0 as <- <-.
    destruct (ok_G_lookup _ _ _ _ HG Hx) as [L [U [HL [HU Hse]]]].
    rewrite (ubound_fun _ _ _ HU _ Hu) in Hse; eauto.
  - (* ST_UBound: ub(X) = ub(B_U) *)
    exists L'; split; [eapply UB_Var; eauto|apply SE_Refl].
Qed.

End Facts.
