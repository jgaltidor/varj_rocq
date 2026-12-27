(** * Renaming preserves well-formedness *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Subtyping SubtypingFacts Wellform.

(** A class's parameter bounds mention only its type parameters.  The
    lemmas below assume it; it follows from a well-formed class table. *)
Definition params_closed : Prop :=
  forall C cd i l u, CT C = Some cd -> nth_error (crng cd) i = Some (l, u) ->
    closed_b (length (cparams cd)) l /\ closed_b (length (cparams cd)) u.

(** ** Masking *)

Lemma length_mask i D : length (mask i D) = length D.
Proof. unfold mask; rewrite length_app, length_firstn, length_map, length_seq; lia. Qed.

Lemma nth_error_mask_lt i D x : x < i -> nth_error (mask i D) x = nth_error D x.
Proof.
  intros H; unfold mask; rewrite nth_error_app.
  rewrite length_firstn, nth_error_firstn.
  destruct (Nat.ltb_spec x (Nat.min i (length D))), (Nat.ltb_spec x i); try lia; auto.
  rewrite nth_error_map, nth_error_seq.
  destruct (Nat.ltb_spec (x - Nat.min i (length D)) (length D - i)); [lia|].
  symmetry; apply nth_error_None; lia.
Qed.

Lemma nth_error_mask_ge i D x :
  i <= x -> x < length D -> nth_error (mask i D) x = Some (noinfo x).
Proof.
  intros H1 H2; unfold mask; rewrite nth_error_app, length_firstn.
  destruct (Nat.ltb_spec x (Nat.min i (length D))); [lia|].
  rewrite nth_error_map, nth_error_seq.
  destruct (Nat.ltb_spec (x - Nat.min i (length D)) (length D - i)); [|lia].
  simpl; f_equal; f_equal; lia.
Qed.

(** A map that fixes the group's own variables commutes with masking. *)
Lemma mask_map f i D :
  (forall j, j < length D -> f (TVar j) = TVar j) ->
  map (emap f) (mask i D) = mask i (map (emap f) D).
Proof.
  intros H; unfold mask; rewrite map_app, firstn_map, length_map; f_equal.
  rewrite map_map; apply map_ext_in; intros j Hj; apply in_seq in Hj.
  unfold noinfo, emap; simpl; rewrite H by lia; reflexivity.
Qed.

Lemma ubound_ren G B B' : ubound G B B' ->
  forall G' ξ, rmorph G G' ξ -> ubound G' (bmap (ren ξ) B) (bmap (ren ξ) B').
Proof.
  induction 1 as [G x l u B Hx _ IH | G D C Ts | G]; intros G' ξ Hr.
  - simpl; eapply UB_Var; [rewrite (Hr _ _ Hx); reflexivity | apply IH, Hr].
  - simpl; apply UB_Ex.
  - apply UB_Bot.
Qed.

Section Facts.

Hypothesis Hsc : super_closed.
Hypothesis Hpc : params_closed.

Lemma bmap_ren_inst_closed n Ts b ξ :
  length Ts = n -> closed_b n b ->
  bmap (ren ξ) (bsubst (inst Ts) b) = bsubst (inst (map (ren ξ) Ts)) b.
Proof. destruct b; simpl; intros; f_equal; apply ren_inst_closed with (n := n); auto. Qed.

Lemma ok_ren :
  (forall G T, ok_t G T -> forall G' ξ, rmorph G G' ξ -> ok_t G' (ren ξ T)) /\
  (forall G C Ts, ok_n G C Ts ->
     forall G' ξ, rmorph G G' ξ -> ok_n G' C (map (ren ξ) Ts)) /\
  (forall G D, ok_rng G D ->
     forall G' ξ, rmorph G G' ξ -> ok_rng G' (map (emap (ren (upren (length D) ξ))) D)) /\
  (forall G B, ok_b G B -> forall G' ξ, rmorph G G' ξ -> ok_b G' (bmap (ren ξ) B)).
Proof.
  apply ok_mutind.
  - (* W_X *)
    intros G x Hx G' ξ Hr; simpl; apply W_X.
    destruct (lookup G x) as [e|] eqn:He; [|congruence].
    rewrite (Hr _ _ He); discriminate.
  - (* W_T *)
    intros G D C Ts _ IHD _ IHN G' ξ Hr; rewrite ren_TEx; apply W_T; auto.
    apply IHN, rmorph_up, Hr.
  - intros G G' ξ Hr; apply W_Obj.
  - (* W_N *)
    intros G C Ts cd HC Hlen _ IH Hb G' ξ Hr; apply W_N with cd; auto.
    + rewrite length_map; auto.
    + intros i T HT; apply nth_error_map_inv in HT as [T0 [HT ->]]; eapply IH; eauto.
    + intros i l u T Hi HT; apply nth_error_map_inv in HT as [T0 [HT ->]].
      destruct (Hb _ _ _ _ Hi HT) as [Hl Hu]; destruct (Hpc _ _ _ _ _ HC Hi) as [Cl Cu].
      rewrite <- !bmap_ren_inst_closed with (n := length (cparams cd)) by auto.
      split; [apply (st_ren Hsc) with (B := bsubst (inst Ts) l) (B' := Some T0) (G := G); auto
             |apply (st_ren Hsc) with (B := Some T0) (B' := bsubst (inst Ts) u) (G := G); auto].
  - (* W_Rng *)
    intros G D _ IHl _ IHu Hub Hst G' ξ Hr.
    pose proof (rmorph_up D G G' ξ Hr) as Hr'; set (D' := map (emap (ren (upren (length D) ξ))) D) in *.
    assert (Hri : forall i, rmorph (mask i D :: G) (mask i D' :: G') (upren (length D) ξ)).
    { intros i; pose proof (rmorph_up (mask i D) G G' ξ Hr) as H.
      rewrite length_mask, mask_map in H; [exact H|].
      intros j Hj; simpl; rewrite upren_lt by auto; reflexivity. }
    assert (Hinv : forall i l u, nth_error D' i = Some (l, u) -> exists l0 u0,
              nth_error D i = Some (l0, u0) /\ l = bmap (ren (upren (length D) ξ)) l0 /\
              u = bmap (ren (upren (length D) ξ)) u0).
    { intros i l u Hi; apply nth_error_map_inv in Hi as [[l0 u0] [Hi Heq]].
      injection Heq as -> ->; eauto. }
    apply W_Rng.
    + intros i l u Hi; destruct (Hinv _ _ _ Hi) as [l0 [u0 [Hi0 [-> ->]]]]; eapply IHl; eauto.
    + intros i l u Hi; destruct (Hinv _ _ _ Hi) as [l0 [u0 [Hi0 [-> ->]]]]; eapply IHu; eauto.
    + intros i l u Hi; destruct (Hinv _ _ _ Hi) as [l0 [u0 [Hi0 [-> ->]]]].
      destruct (Hub _ _ _ Hi0) as [L [U [HL [HU Hse]]]].
      exists (bmap (ren (upren (length D) ξ)) L), (bmap (ren (upren (length D) ξ)) U).
      repeat split; try (eapply ubound_ren; eauto).
      exact (se_ren Hsc _ _ _ Hse _ _ (Hri i)).
    + intros i l u Hi; destruct (Hinv _ _ _ Hi) as [l0 [u0 [Hi0 [-> ->]]]].
      exact (st_ren Hsc _ _ _ (Hst _ _ _ Hi0) _ _ (Hri i)).
  - intros G G' ξ Hr; apply W_B.
  - intros G T _ IH G' ξ Hr; apply W_Some; auto.
Qed.

(** Parts of [ok_ren]; [ok_t_ren] below states the first one with its
    hypotheses together. *)
Lemma ok_n_ren G C Ts : ok_n G C Ts ->
  forall G' ξ, rmorph G G' ξ -> ok_n G' C (map (ren ξ) Ts).
Proof. exact (proj1 (proj2 ok_ren) G C Ts). Qed.

Lemma ok_rng_ren G D : ok_rng G D ->
  forall G' ξ, rmorph G G' ξ -> ok_rng G' (map (emap (ren (upren (length D) ξ))) D).
Proof. exact (proj1 (proj2 (proj2 ok_ren)) G D). Qed.

Lemma ok_t_ren G T G' ξ : ok_t G T -> rmorph G G' ξ -> ok_t G' (ren ξ T).
Proof. intros H Hr; exact (proj1 ok_ren _ _ H _ _ Hr). Qed.

Lemma ok_p_ren G P G' ξ : ok_p G P -> rmorph G G' ξ -> ok_p G' (pmap (ren ξ) P).
Proof. destruct P; simpl; eauto using ok_t_ren. Qed.

Lemma ok_ctx_ren G Ds G' ξ : ok_ctx G Ds -> rmorph G G' ξ -> ok_ctx G' (gren ξ Ds).
Proof.
  intros H Hr; induction Ds as [|D Ds IH]; simpl in *; auto.
  destruct H as [HDs HD]; split; auto.
  pose proof (ok_rng_ren _ _ HD _ _ (rmorph_groups Ds G G' ξ Hr)) as H.
  erewrite map_emap_ext; [exact H|]; intros; apply ren_ext; intros; apply upren_add.
Qed.

End Facts.
