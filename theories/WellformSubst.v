(** * Substitution preserves well-formedness (TameFJ Lemma 19) *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Subtyping SubtypingFacts Wellform WellformFacts UBound.

(** Every variable's upper bound has an upper bound ub. *)
Definition ubex (G : ctx) : Prop :=
  forall x l u, lookup G x = Some (l, u) -> exists U, ubound G u U.

(** W-Rng's ub premise for every entry of a range. *)
Definition rngfacts (G : ctx) (D : rng) : Prop :=
  forall i l u, nth_error D i = Some (l, u) ->
    exists L U, ubound (mask i D :: G) l L /\ ubound (mask i D :: G) u U /\
                se (mask i D :: G) L U.

Lemma ok_rng_facts G D : ok_rng G D -> rngfacts G D.
Proof. intros H; inversion H; subst; auto. Qed.

Lemma up_lt n σ i : i < n -> up n σ i = TVar i.
Proof. intros; unfold up; destruct (Nat.ltb_spec i n); [auto|lia]. Qed.

Lemma ubound_ok_ex G T : ubex G -> ok_t G T -> exists L, ubound G (Some T) L.
Proof.
  intros HG HT; inversion HT as [G0 x Hx| G0 D C Ts _ _]; subst.
  - destruct (lookup G x) as [[l u]|] eqn:E; [|congruence].
    destruct (HG _ _ _ E) as [U HU]; exists U; eapply UB_Var; eauto.
  - eexists; apply UB_Ex.
Qed.

(** An upper bound ub exists after substitution, if each variable either
    becomes a variable with the substituted bounds or gets a type with one. *)
Lemma ubound_subst_ex G G' σ B L :
  ubound G B L ->
  (forall x l u, lookup G x = Some (l, u) ->
     (exists x', σ x = TVar x' /\ lookup G' x' = Some (bsubst σ l, bsubst σ u)) \/
     (exists L', ubound G' (Some (σ x)) L')) ->
  exists L', ubound G' (bsubst σ B) L'.
Proof.
  induction 1 as [G x l u B Hx _ IH | G D C Ts | G]; intros H.
  - destruct (H _ _ _ Hx) as [[x' [E Hx']]|[L' HL']].
    + destruct (IH H) as [L' HL']; exists L'; simpl; rewrite E; eapply UB_Var; eauto.
    + exists L'; exact HL'.
  - eexists; cbn [bsubst bmap option_map]; rewrite subst_TEx; apply UB_Ex.
  - exists None; apply UB_Bot.
Qed.

Section Facts.

Hypothesis Hsc : super_closed.
Hypothesis Hpc : params_closed.

Lemma rngfacts_lift G D x l u L' :
  rngfacts G D -> nth_error D x = Some (l, u) -> ubound (D :: G) u L' ->
  exists L, ubound (D :: G) l L /\ se (D :: G) L L'.
Proof.
  intros HD Hx Hu.
  destruct (HD _ _ _ Hx) as [L [U [HL [HU Hse]]]].
  pose proof (refines_mask x D G) as R.
  apply (ubound_refine _ _ _ HU _) in R as HU'.
  rewrite (ubound_fun _ _ _ HU' _ Hu) in Hse.
  exists L; split; [eapply ubound_refine; eauto|].
  exact (se_refine _ _ _ Hse _ R).
Qed.

Lemma ubex_cons D G : ubex G -> rngfacts G D -> ubex (D :: G).
Proof.
  intros HG HD x l u Hx.
  destruct (lt_dec x (length D)).
  - rewrite lookup_here in Hx by auto.
    destruct (HD _ _ _ Hx) as [L [U [_ [HU _]]]].
    exists U; eapply ubound_refine; [exact HU|apply refines_mask].
  - replace x with (length D + (x - length D)) in Hx by lia.
    rewrite lookup_there in Hx.
    destruct (lookup G (x - length D)) as [[l0 u0]|] eqn:Hy; [|discriminate].
    simpl in Hx; injection Hx as <- <-.
    destruct (HG _ _ _ Hy) as [U HU].
    exists (bmap (ren (shift (length D))) U); eapply ubound_ren; eauto using rmorph_shift.
Qed.

Lemma ok_G_ubex G : ok_G G -> ubex G.
Proof.
  unfold ok_G; induction G as [|D G IH]; intros HG.
  - intros x l u Hx; discriminate.
  - destruct HG as [HG HD]; rewrite app_nil_r in HD.
    apply ubex_cons; auto; apply ok_rng_facts; auto.
Qed.

Lemma ubok_cons_facts D G : ubok G -> rngfacts G D -> ubok (D :: G).
Proof. intros HG HD; apply (ubok_cons Hsc); auto; intros; eapply rngfacts_lift; eauto. Qed.

(** The conditions under which substitution preserves well-formedness. *)
Definition wfs (G G' : ctx) (σ : nat -> typ) : Prop :=
  smorph G G' σ /\ (forall x, lookup G x <> None -> ok_t G' (σ x)) /\ ubok G' /\ ubex G'.

Lemma wfs_intro G G' σ :
  smorph G G' σ -> (forall x, lookup G x <> None -> ok_t G' (σ x)) -> ok_G G' -> wfs G G' σ.
Proof. intros; split; [auto|split; [auto|split]]; [apply (ok_G_ubok Hsc)|apply ok_G_ubex]; auto. Qed.

Lemma wfs_up D G G' σ :
  wfs G G' σ -> rngfacts G' (map (esubst (up (length D) σ)) D) ->
  wfs (D :: G) (map (esubst (up (length D) σ)) D :: G') (up (length D) σ).
Proof.
  intros [Hm [Hok [Hub Hex]]] HD; set (D' := map (esubst (up (length D) σ)) D) in *.
  assert (HDl : length D' = length D) by apply length_map.
  split; [|split; [|split]].
  - apply (smorph_up Hsc); auto.
  - intros x Hx; destruct (lt_dec x (length D)).
    + rewrite up_lt by auto; apply W_X; rewrite lookup_here by lia.
      rewrite <- HDl in l; apply nth_error_Some in l; auto.
    + unfold up; destruct (Nat.ltb_spec x (length D)); [lia|].
      replace x with (length D + (x - length D)) in Hx by lia.
      rewrite lookup_there in Hx.
      destruct (lookup G (x - length D)) eqn:Hy; [|simpl in Hx; congruence].
      rewrite <- HDl; eapply ok_t_ren; eauto using rmorph_shift.
      apply Hok; congruence.
  - apply ubok_cons_facts; auto.
  - apply ubex_cons; auto.
Qed.

Lemma bsubst_inst_closed n Ts b σ :
  length Ts = n -> closed_b n b ->
  bsubst σ (bsubst (inst Ts) b) = bsubst (inst (map (subst σ) Ts)) b.
Proof. destruct b; simpl; intros; f_equal; apply subst_inst_closed with (n := n); auto. Qed.

(** The masked context of entry [i] maps to the substituted range's. *)
Lemma smorph_mask i D G G' σ :
  smorph G G' σ ->
  smorph (mask i D :: G) (mask i (map (esubst (up (length D) σ)) D) :: G') (up (length D) σ).
Proof.
  intros Hm; pose proof (smorph_up Hsc (mask i D) G G' σ Hm) as H.
  rewrite length_mask in H; unfold esubst in H |- *; rewrite mask_map in H; [exact H|].
  intros j Hj; simpl; rewrite up_lt by auto; reflexivity.
Qed.

(** TameFJ Lemma 19: substitution preserves well-formedness, for a
    substitution [σ] that meets [wfs].  By mutual induction on the
    well-formedness judgments; [ok_t_subst], [ok_n_subst] and
    [ok_rng_subst] below state the parts the other files use. *)
Lemma ok_subst :
  (forall G T, ok_t G T -> forall G' σ, wfs G G' σ -> ok_t G' (subst σ T)) /\
  (forall G C Ts, ok_n G C Ts ->
     forall G' σ, wfs G G' σ -> ok_n G' C (map (subst σ) Ts)) /\
  (forall G D, ok_rng G D ->
     forall G' σ, wfs G G' σ -> ok_rng G' (map (esubst (up (length D) σ)) D)) /\
  (forall G B, ok_b G B -> forall G' σ, wfs G G' σ -> ok_b G' (bsubst σ B)).
Proof.
  apply ok_mutind.
  - (* W_X *)
    intros G x Hx G' σ [_ [Hok _]]; apply Hok; auto.
  - (* W_T *)
    intros G D C Ts _ IHD _ IHN G' σ Hw; rewrite subst_TEx; apply W_T.
    + apply IHD; auto.
    + apply IHN, wfs_up; auto; apply ok_rng_facts, IHD; auto.
  - intros G G' σ Hw; apply W_Obj.
  - (* W_N *)
    intros G C Ts cd HC Hlen _ IH Hb G' σ [Hm Hw]; apply W_N with cd; auto.
    + rewrite length_map; auto.
    + intros i T HT; apply nth_error_map_inv in HT as [T0 [HT ->]]; eapply IH; eauto; split; auto.
    + intros i l u T Hi HT; apply nth_error_map_inv in HT as [T0 [HT ->]].
      destruct (Hb _ _ _ _ Hi HT) as [Hl Hu]; destruct (Hpc _ _ _ _ _ HC Hi) as [Cl Cu].
      rewrite <- !bsubst_inst_closed with (n := length (cparams cd)) by auto.
      split; [apply (st_subst Hsc) with (B := bsubst (inst Ts) l) (B' := Some T0) (G := G); auto
             |apply (st_subst Hsc) with (B := Some T0) (B' := bsubst (inst Ts) u) (G := G); auto].
  - (* W_Rng *)
    intros G D _ IHl _ IHu Hub Hst G' σ Hw.
    destruct Hw as [Hm [Hok [HubG' HexG']]].
    set (σ' := up (length D) σ); set (D' := map (esubst σ') D).
    assert (HDl : length D' = length D) by apply length_map.
    assert (Hinv : forall i l u, nth_error D' i = Some (l, u) -> exists l0 u0,
              nth_error D i = Some (l0, u0) /\ l = bsubst σ' l0 /\ u = bsubst σ' u0).
    { intros i l u Hi; apply nth_error_map_inv in Hi as [[l0 u0] [Hi Heq]].
      injection Heq as -> ->; eauto. }
    (* W-Rng's subtyping premise, substituted *)
    assert (Hst' : forall i l u, nth_error D' i = Some (l, u) -> st (mask i D' :: G') l u).
    { intros i l u Hi; destruct (Hinv _ _ _ Hi) as [l0 [u0 [Hi0 [-> ->]]]].
      exact (st_subst Hsc _ _ _ (Hst _ _ _ Hi0) _ _ (smorph_mask i D G G' σ Hm)). }
    (* ub exists for the substituted upper bounds *)
    assert (Hex' : forall i l0 u0 U, nth_error D i = Some (l0, u0) ->
              ubound (mask i D :: G) u0 U ->
              exists U', ubound (mask i D' :: G') (bsubst σ' u0) U').
    { intros i l0 u0 U Hi HU; eapply ubound_subst_ex; [exact HU|].
      intros x l u Hx; destruct (lt_dec x (length D)).
      - left; exists x; split; [apply up_lt; auto|].
        rewrite lookup_here in Hx by (rewrite length_mask; auto).
        rewrite lookup_here by (rewrite length_mask, HDl; auto).
        unfold D'; rewrite <- (mask_map (subst σ')).
        + rewrite nth_error_map, Hx; reflexivity.
        + intros j Hj; simpl; unfold σ'; rewrite up_lt by auto; reflexivity.
      - right; unfold σ', up; destruct (Nat.ltb_spec x (length D)); [lia|].
        replace x with (length (mask i D) + (x - length D)) in Hx
          by (rewrite length_mask; unfold rng, entry, bnd in *; lia).
        rewrite lookup_there in Hx.
        destruct (lookup G (x - length D)) eqn:Hy; [|discriminate].
        destruct (ubound_ok_ex G' (σ (x - length D)) HexG') as [L0 HL0];
          [apply Hok; congruence|].
        exists (bmap (ren (shift (length D))) L0).
        pose proof (rmorph_shift (mask i D') G') as Rs; rewrite length_mask, HDl in Rs.
        exact (ubound_ren _ _ _ HL0 _ _ Rs). }
    (* the ub premise, by strong induction on the entry *)
    assert (Hfacts : rngfacts G' D').
    { intros i; induction i as [i IH] using lt_wf_ind; intros l u Hi.
      destruct (Hinv _ _ _ Hi) as [l0 [u0 [Hi0 [-> ->]]]].
      destruct (Hub _ _ _ Hi0) as [L [U [HL [HU Hse]]]].
      destruct (Hex' _ _ _ _ Hi0 HU) as [U' HU'].
      assert (Hok_i : ubok (mask i D' :: G')).
      { apply (ubok_cons Hsc); auto; intros x l u L' Hx Hu.
        destruct (lt_dec x i) as [Hxi|Hxi].
        - rewrite nth_error_mask_lt in Hx by auto.
          destruct (IH x Hxi _ _ Hx) as [Lx [Ux [HLx [HUx Hsex]]]].
          pose proof (refines_mask_le x i D' G' (Nat.lt_le_incl _ _ Hxi)) as R.
          apply (ubound_refine _ _ _ HUx _) in R as HUx'.
          rewrite (ubound_fun _ _ _ HUx' _ Hu) in Hsex.
          exists Lx; split; [eapply ubound_refine; eauto|].
          exact (se_refine _ _ _ Hsex _ R).
        - assert (x < length D') by
            (rewrite <- length_mask with (i := i); apply nth_error_Some; intros E;
             unfold rng, entry, bnd in *; congruence).
          rewrite nth_error_mask_ge in Hx by lia; injection Hx as <- <-.
          exists None; split; [apply UB_Bot|apply SE_Bot]. }
      destruct (ubound_st _ _ _ (Hst' _ _ _ Hi) Hok_i _ HU') as [L' [HL' Hse']].
      exists L', U'; auto. }
    pose proof (wfs_up D G G' σ (conj Hm (conj Hok (conj HubG' HexG'))) Hfacts) as Hw'.
    apply W_Rng; auto.
    + intros i l u Hi; destruct (Hinv _ _ _ Hi) as [l0 [u0 [Hi0 [-> ->]]]]; eapply IHl; eauto.
    + intros i l u Hi; destruct (Hinv _ _ _ Hi) as [l0 [u0 [Hi0 [-> ->]]]]; eapply IHu; eauto.
  - intros G G' σ Hw; apply W_B.
  - intros G T _ IH G' σ Hw; apply W_Some; auto.
Qed.

(** [ok_subst] for types, class types and ranges separately. *)
Lemma ok_t_subst G T : ok_t G T -> forall G' σ, wfs G G' σ -> ok_t G' (subst σ T).
Proof. exact (proj1 ok_subst G T). Qed.

Lemma ok_n_subst G C Ts : ok_n G C Ts ->
  forall G' σ, wfs G G' σ -> ok_n G' C (map (subst σ) Ts).
Proof. exact (proj1 (proj2 ok_subst) G C Ts). Qed.

Lemma ok_rng_subst G D : ok_rng G D ->
  forall G' σ, wfs G G' σ -> ok_rng G' (map (esubst (up (length D) σ)) D).
Proof. exact (proj1 (proj2 (proj2 ok_subst)) G D). Qed.

End Facts.
