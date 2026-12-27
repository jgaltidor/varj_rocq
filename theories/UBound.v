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

Lemma lookup_ge D G x :
  length D <= x -> lookup (D :: G) x = option_map (emap (ren (shift (length D)))) (lookup G (x - length D)).
Proof. intros H; simpl; destruct (Nat.ltb_spec x (length D)); [lia|reflexivity]. Qed.

(** ** Refining a context

    [refines G1 G2]: each variable has the same bounds in both, or bounds
    [⊥-X] in [G1], which add nothing.  Masked contexts refine the full one. *)

Definition refines (G1 G2 : ctx) : Prop :=
  forall x, lookup G1 x = lookup G2 x \/ lookup G1 x = Some (noinfo x).

Lemma refines_push D G1 G2 : refines G1 G2 -> refines (D :: G1) (D :: G2).
Proof.
  intros H x; destruct (lt_dec x (length D)).
  - left; rewrite !lookup_here by auto; reflexivity.
  - rewrite !lookup_ge by lia; destruct (H (x - length D)) as [E|E]; rewrite E; [auto|].
    right; unfold noinfo, emap; simpl; repeat f_equal; unfold shift; lia.
Qed.

Lemma refines_mask_le j i D G : j <= i -> refines (mask j D :: G) (mask i D :: G).
Proof.
  intros Hji x; destruct (lt_dec x (length D)).
  - rewrite !lookup_here by (rewrite length_mask; auto).
    destruct (lt_dec x j).
    + left; rewrite !nth_error_mask_lt by lia; reflexivity.
    + right; apply nth_error_mask_ge; lia.
  - left; rewrite !lookup_ge by (rewrite length_mask; lia); rewrite !length_mask; reflexivity.
Qed.

Lemma mask_full D : mask (length D) D = D.
Proof. unfold mask; rewrite firstn_all, Nat.sub_diag; simpl; apply app_nil_r. Qed.

Lemma refines_mask i D G : refines (mask i D :: G) (D :: G).
Proof.
  intros x; destruct (le_lt_dec i (length D)).
  - pose proof (refines_mask_le i (length D) D G l x) as H; rewrite mask_full in H; exact H.
  - left; unfold mask; rewrite firstn_all2 by lia.
    replace (length D - i) with 0 by lia; simpl; rewrite app_nil_r; reflexivity.
Qed.

(** ≺:, v(T, U), ⊏: and <: carry over to a context that [refines] the
    original one: giving variables real bounds in place of [⊥-X] keeps
    every derivation.  This moves a judgment out of a masked context
    ([mask]).  [sd_refine], [vsub_refine], [se_refine] and [st_refine]
    below state each part. *)
Lemma sub_refine :
  (forall G N N', sd G N N' -> forall G2, refines G G2 -> sd G2 N N') /\
  (forall G v T U, vsub G v T U -> forall G2, refines G G2 -> vsub G2 v T U) /\
  (forall G B B', se G B B' -> forall G2, refines G G2 -> se G2 B B') /\
  (forall G B B', st G B B' -> forall G2, refines G G2 -> st G2 B B').
Proof.
  apply sub_mutind; intros; eauto using refines_push.
  - eapply SD_Super; eauto.
  - apply SD_Var; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - constructor.
  - apply SE_SD; eauto using refines_push.
  - apply SE_Refl.
  - eapply SE_Tran; eauto.
  - apply SE_Bot.
  - apply SE_Pack; eauto using refines_push.
  - apply ST_SE; eauto.
  - eapply ST_Tran; eauto.
  - destruct (H x) as [E|E]; rewrite e in E.
    + eapply ST_LBound; eauto.
    + injection E as -> ->; apply ST_SE, SE_Bot.
  - destruct (H x) as [E|E]; rewrite e in E.
    + eapply ST_UBound; eauto.
    + injection E as -> ->; apply ST_SE, SE_Refl.
Qed.

(** [sub_refine] for each relation separately. *)
Lemma sd_refine G N N' : sd G N N' -> forall G2, refines G G2 -> sd G2 N N'.
Proof. exact (proj1 sub_refine G N N'). Qed.

Lemma vsub_refine G v T U : vsub G v T U -> forall G2, refines G G2 -> vsub G2 v T U.
Proof. exact (proj1 (proj2 sub_refine) G v T U). Qed.

Lemma se_refine G B B' : se G B B' -> forall G2, refines G G2 -> se G2 B B'.
Proof. exact (proj1 (proj2 (proj2 sub_refine)) G B B'). Qed.

Lemma st_refine G B B' : st G B B' -> forall G2, refines G G2 -> st G2 B B'.
Proof. exact (proj2 (proj2 (proj2 sub_refine)) G B B'). Qed.

Lemma ubound_refine G1 B L : ubound G1 B L -> forall G2, refines G1 G2 -> ubound G2 B L.
Proof.
  induction 1 as [G x l u B Hx _ IH | G D C Ts | G]; intros G2 HR.
  - destruct (HR x) as [E|E]; rewrite Hx in E.
    + eapply UB_Var; eauto.
    + injection E as -> ->; apply IH, HR.
  - apply UB_Ex.
  - apply UB_Bot.
Qed.

Lemma ubound_shift_inv D G B L :
  ubound (D :: G) (bmap (ren (shift (length D))) B) L ->
  exists L0, ubound G B L0 /\ L = bmap (ren (shift (length D))) L0.
Proof.
  intros H; remember (D :: G) as G1; remember (bmap (ren (shift (length D))) B) as B1.
  revert B HeqB1; induction H as [G1 x l u B1 Hx Hu IH | G1 D1 C Ts | G1];
    intros B HB; subst.
  - destruct B as [[y|D1 C Ts]|]; simpl in HB; try discriminate.
    injection HB as Hxy; unfold shift in Hxy; subst x.
    rewrite lookup_there in Hx.
    destruct (lookup G y) as [[l0 u0]|] eqn:Hy; [|discriminate].
    simpl in Hx; injection Hx as <- <-.
    destruct (IH eq_refl u0 eq_refl) as [L0 [HL0 ->]].
    exists L0; split; [eapply UB_Var; eauto|reflexivity].
  - destruct B as [[y|D2 C2 Ts2]|]; simpl in HB; try discriminate.
    exists (Some (TEx D2 C2 Ts2)); split; [apply UB_Ex|simpl; congruence].
  - destruct B; simpl in HB; try discriminate.
    exists None; split; [apply UB_Bot|reflexivity].
Qed.

(** What Lemma 17 uses of a well-formed context: for each variable, ub of
    its lower bound refines ub of its upper bound. *)
Definition ubok (G : ctx) : Prop :=
  forall x l u L', lookup G x = Some (l, u) -> ubound G u L' ->
    exists L, ubound G l L /\ se G L L'.

Section Facts.

Hypothesis Hsc : super_closed.

Lemma ubok_cons D G :
  ubok G ->
  (forall x l u L', nth_error D x = Some (l, u) -> ubound (D :: G) u L' ->
     exists L, ubound (D :: G) l L /\ se (D :: G) L L') ->
  ubok (D :: G).
Proof.
  intros HG HD x l u L' Hx Hu.
  destruct (lt_dec x (length D)).
  - rewrite lookup_here in Hx by auto; exact (HD x l u L' Hx Hu).
  - replace x with (length D + (x - length D)) in Hx by lia.
    rewrite lookup_there in Hx.
    destruct (lookup G (x - length D)) as [[l0 u0]|] eqn:Hy; [|discriminate].
    simpl in Hx; injection Hx as <- <-.
    destruct (ubound_shift_inv _ _ _ _ Hu) as [L0 [HL0 ->]].
    destruct (HG _ _ _ _ Hy HL0) as [L1 [HL1 Hse]].
    exists (bmap (ren (shift (length D))) L1); split.
    + eapply ubound_ren; eauto using rmorph_shift.
    + exact (se_ren Hsc _ _ _ Hse _ _ (rmorph_shift D G)).
Qed.

(** A range's W-Rng facts, moved from the masked contexts to the full one. *)
Lemma ok_rng_ubfacts G D x l u L' :
  ok_rng G D -> nth_error D x = Some (l, u) -> ubound (D :: G) u L' ->
  exists L, ubound (D :: G) l L /\ se (D :: G) L L'.
Proof.
  intros HD Hx Hu; inversion HD as [G0 D0 _ _ Hub _]; subst.
  destruct (Hub _ _ _ Hx) as [L [U [HL [HU Hse]]]].
  pose proof (refines_mask x D G) as R.
  apply (ubound_refine _ _ _ HU _) in R as HU'.
  rewrite (ubound_fun _ _ _ HU' _ Hu) in Hse.
  exists L; split; [eapply ubound_refine; eauto|].
  exact (se_refine _ _ _ Hse _ R).
Qed.

Lemma ok_G_ubok G : ok_G G -> ubok G.
Proof.
  unfold ok_G; induction G as [|D G IH]; intros HG.
  - intros x l u L' Hx; discriminate.
  - destruct HG as [HG HD]; rewrite app_nil_r in HD.
    apply ubok_cons; auto; intros; eapply ok_rng_ubfacts; eauto.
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

Lemma ubound_st G B B' : st G B B' -> ubok G ->
  forall L', ubound G B' L' -> exists L, ubound G B L /\ se G L L'.
Proof.
  induction 1 as [G B B' Hse | G B1 B2 B3 _ IH1 _ IH2 | G x l u Hx | G x l u Hx];
    intros HG L' HL'.
  - eapply ubound_se; eauto.
  - destruct (IH2 HG _ HL') as [L2 [H2 S2]]; destruct (IH1 HG _ H2) as [L1 [H1 S1]].
    exists L1; split; [auto|eapply SE_Tran; eauto].
  - (* ST_LBound: ub(B_L) ⊏: ub(B_U) = ub(X), by W-Rng *)
    inversion HL' as [G0 x0 l0 u0 B0 Hx0 Hu| |]; subst.
    rewrite Hx in Hx0; injection Hx0 as <- <-; eauto.
  - (* ST_UBound: ub(X) = ub(B_U) *)
    exists L'; split; [eapply UB_Var; eauto|apply SE_Refl].
Qed.

End Facts.
