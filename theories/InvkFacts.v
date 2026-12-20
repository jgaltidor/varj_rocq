(** * Method calls on values

    The facts that subject reduction's R-Invk case and progress share.  A
    call whose receiver and arguments are values is typed by T-Invk with
    an output context that [close_out] closes with the values' witnesses.
    The closed static call is compared with R-Invk's: the runtime class's
    signature specializes the closed static one ([sig_sub]), and R-Invk's
    type arguments, if equivalent to the closed static ones, satisfy the
    runtime signature's bounds and give a subtype of the static result. *)

From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Variance Subtyping SubtypingFacts Lookup
  Wellform WellformFacts UBound WellformSubst Typing TypingFacts ClassTableFacts
  TypingSubst LookupFacts MatchFacts Inversion Closing MethodBody Reduction.

(** ** Small facts *)

Lemma closed0 T : ok_t [] T -> forall σ, subst σ T = T.
Proof.
  intros H σ; rewrite <- (subst_var T) at 2; apply (proj1 ok_closed _ _ H).
  intros i Hi; cbn in Hi; lia.
Qed.

Lemma closed0_ren T : ok_t [] T -> forall ξ, ren ξ T = T.
Proof. intros H ξ; rewrite ren_as_subst; apply closed0, H. Qed.

Lemma value_inv v : value v ->
  exists C Ts vs, v = ENew C Ts vs /\ forall i v', nth_error vs i = Some v' -> value v'.
Proof. intros H; inversion H; eauto. Qed.

Lemma list_choice {A B} (P : nat -> A -> B -> Prop) (l : list A) :
  (forall i a, nth_error l i = Some a -> exists b, P i a b) ->
  exists l', length l' = length l /\
    forall i a b, nth_error l i = Some a -> nth_error l' i = Some b -> P i a b.
Proof.
  revert P; induction l as [|a l IH]; intros P H.
  - exists []; split; auto; intros [] ? ? E; discriminate.
  - destruct (H 0 a eq_refl) as [b Hb].
    destruct (IH (fun i => P (S i))) as [l' [Hl Hl']]; [intros i a' Ha'; exact (H (S i) a' Ha')|].
    exists (b :: l'); split; [simpl; auto|].
    intros [|i] a' b' Ha Hb'; simpl in *; [injection Ha as <-; injection Hb' as <-; auto|eauto].
Qed.

Lemma nth_error_lt_some {A B} (l1 : list A) (l2 : list B) i a :
  length l1 = length l2 -> nth_error l1 i = Some a -> exists b, nth_error l2 i = Some b.
Proof.
  intros Hl H; destruct (nth_error l2 i) eqn:E; eauto.
  apply nth_error_None in E; assert (i < length l1) by (apply nth_error_Some; congruence); lia.
Qed.

(** Equivalent substitutions, in the empty context. *)
Definition equiv_s (σ σ' : nat -> typ) : Prop :=
  forall x, st [] (Some (σ x)) (Some (σ' x)) /\ st [] (Some (σ' x)) (Some (σ x)).

Lemma equiv_s_sym σ σ' : equiv_s σ σ' -> equiv_s σ' σ.
Proof. intros H x; destruct (H x); split; auto. Qed.

Lemma equiv_cons Ts Ts' :
  length Ts = length Ts' ->
  (forall j T T', nth_error Ts j = Some T -> nth_error Ts' j = Some T' ->
     st [] (Some T) (Some T') /\ st [] (Some T') (Some T)) ->
  equiv_s (cons_n Ts TVar) (cons_n Ts' TVar).
Proof.
  intros Hl H x; destruct (Nat.lt_ge_cases x (length Ts)) as [Hx|Hx].
  - rewrite !cons_n_lt by lia.
    destruct (nth_error Ts x) as [T|] eqn:E; [|apply nth_error_None in E; lia].
    destruct (nth_error Ts' x) as [T'|] eqn:E'; [|apply nth_error_None in E'; lia].
    rewrite (nth_error_nth _ _ _ E), (nth_error_nth _ _ _ E'); exact (H _ _ _ E E').
  - rewrite !cons_n_ge by lia; rewrite Hl; split; apply ST_SE, SE_Refl.
Qed.

Section Lift.

Hypothesis Hct : CT_ok.

Lemma equiv_lift G0 t σ σ' :
  ok_t G0 t -> equiv_s σ σ' -> st [] (Some (subst σ t)) (Some (subst σ' t)).
Proof.
  intros H He; apply (proj1 (lift_ok (CT_super_closed Hct) (CT_Object Hct)) _ _ H).
  intros x; apply vsub_mono with Inv; [destruct (var_t x t); reflexivity|].
  constructor; apply He.
Qed.

Lemma equiv_lift_b G0 b σ σ' :
  ok_b G0 b -> equiv_s σ σ' -> st [] (bsubst σ b) (bsubst σ' b).
Proof.
  intros H He; destruct H as [G|G T HT]; [apply ST_SE, SE_Refl|].
  exact (equiv_lift _ _ _ _ HT He).
Qed.

(** A value is typed with its runtime type. *)
Lemma value_rtype Γ C Ts vs T Ds :
  typing [] Γ (ENew C Ts vs) T Ds -> typing [] Γ (ENew C Ts vs) (TEx [] C Ts) [].
Proof.
  intros H; destruct (inv_new (CT_super_closed Hct) _ _ _ _ _ _ _ H)
    as [fs [Us [Hok [Hf [Hl1 [Hl2 [Hft [Hty _]]]]]]]].
  eapply T_New; eauto.
Qed.

(** ≺: gives <: on class types. *)
Lemma sd_st G C Ts C' Ts' :
  sd G (C, Ts) (C', Ts') -> st G (Some (TEx [] C Ts)) (Some (TEx [] C' Ts')).
Proof.
  intros H; apply ST_SE, SE_SD.
  exact (proj1 sub_refine _ _ _ H _ (refines_nil_group' G)).
Qed.

End Lift.

(** ** The closed static call *)

Section Invk.

Hypothesis Hct : CT_ok.

Variables (C : cname) (Ts : list typ) (vs' : list exp) (m : mname) (Ps : list ptyp)
  (vs : list exp) (D : rng) (C0 : cname) (Ts0 : list typ) (Dm : rng) (Us : list typ)
  (U : typ) (Tas Tms : list typ) (Ws : list typ) (Wss : list (list typ)).

Hypothesis Hrcv : typing [] [] (ENew C Ts vs') (TEx D C0 Ts0) [].
Hypothesis Hmt : mtype m (C0, Ts0) (Dm, Us, U).
Hypothesis HPs : forall i P, nth_error Ps i = Some P -> ok_p [] P.
Hypothesis HlenP : length Ps = length Dm.
Hypothesis HlenTms : length Tms = length Dm.
Hypothesis HTas : length Tas = length vs.
Hypothesis HUs : length Us = length vs.
Hypothesis Hargs : forall i ei Ti, nth_error vs i = Some ei -> nth_error Tas i = Some Ti ->
  typing [] [] ei Ti [].
Hypothesis Hmatch : matches Ps Tms (ren (shift (osize D Tas))) (minst D Tas Tms)
  (sift (length Dm) (combine (arg_bodies D Tas) Us)).
Hypothesis Hargst : forall i R Ui, nth_error (arg_bodies D Tas) i = Some R ->
  nth_error Us i = Some Ui -> st (out D Tas ++ []) (Some R) (Some (subst (minst D Tas Tms) Ui)).
Hypothesis Hbnd : forall i l u T, nth_error Dm i = Some (l, u) -> nth_error Tms i = Some T ->
  st (out D Tas ++ []) (bsubst (minst D Tas Tms) l) (Some T) /\
  st (out D Tas ++ []) (Some T) (bsubst (minst D Tas Tms) u).
Hypothesis HWs : cwits D Ws.
Hypothesis Hsdr : sd [] (C, Ts) (C0, map (subst (pack Ws 0)) Ts0).
Hypothesis HWss : length Wss = length Tas.
Hypothesis Hargw : forall i T Wsi, nth_error Tas i = Some T -> nth_error Wss i = Some Wsi ->
  exists Di Ci Tsi Ci' Tsi' vsi, T = TEx Di Ci Tsi /\ nth_error vs i = Some (ENew Ci' Tsi' vsi) /\
    cwits Di Wsi /\ sd [] (Ci', Tsi') (Ci, map (subst (pack Wsi 0)) Tsi).

Local Abbreviation ρ := (close_out Ws Tas Wss).
Local Abbreviation Tms1 := (map (subst (close_out Ws Tas Wss)) Tms).
Local Abbreviation σ1 := (cons_n (map (subst (close_out Ws Tas Wss)) Tms) TVar).
Local Abbreviation Dms := (map (esubst (up (length Dm) (pack Ws 0))) Dm).
Local Abbreviation Uss := (map (subst (up (length Dm) (pack Ws 0))) Us).
Local Abbreviation Us_ := (subst (up (length Dm) (pack Ws 0)) U).

Lemma static_glen i T Wsi : nth_error Tas i = Some T -> nth_error Wss i = Some Wsi ->
  length Wsi = glen T.
Proof.
  intros Hi HW; destruct (Hargw _ _ _ Hi HW) as [Di [Ci [Tsi [? [? [? [-> [_ [[Hl _] _]]]]]]]]].
  exact Hl.
Qed.

Lemma static_tex i T : nth_error Tas i = Some T -> exists Di Ci Tsi, T = TEx Di Ci Tsi.
Proof.
  intros Hi; destruct (nth_error_lt_some Tas Wss i T (eq_sym HWss) Hi) as [Wsi HW].
  destruct (Hargw _ _ _ Hi HW) as [Di [Ci [Tsi [_ [_ [_ [-> _]]]]]]]; eauto.
Qed.

Lemma smorph_rho : smorph (out D Tas ++ []) [] ρ.
Proof.
  apply (smorph_close D Ws Tas Wss (proj1 HWs) HWss static_glen HWs).
  intros i T Wsi Hi HW.
  destruct (Hargw _ _ _ Hi HW) as [Di [Ci [Tsi [? [? [? [-> [_ [Hc _]]]]]]]]]; exact Hc.
Qed.

Lemma static_sig : exists s', mtype m (C, Ts) s' /\ sig_sub [] s' (Dms, Uss, Us_).
Proof.
  pose proof (mtype_subst (CT_super_closed Hct) (CT_methods_closed Hct) _ _ _ Hmt (pack Ws 0)) as H.
  unfold nsubst in H; cbn [fst snd sig_subst] in H.
  exact (sd_mtype Hct _ _ _ Hsdr _ _ H).
Qed.

Lemma static_bnd i l u T : nth_error Dms i = Some (l, u) -> nth_error Tms1 i = Some T ->
  st [] (bsubst σ1 l) (Some T) /\ st [] (Some T) (bsubst σ1 u).
Proof.
  intros Hi HT; apply nth_error_map_inv in Hi as [[l0 u0] [Hi E]].
  apply nth_error_map_inv in HT as [T0 [HT ->]].
  unfold esubst, emap in E; cbn [fst snd] in E; injection E as -> ->.
  destruct (Hbnd _ _ _ _ Hi HT) as [A B].
  pose proof (proj2 (proj2 (proj2 (sub_subst (CT_super_closed Hct)))) _ _ _ A _ _ smorph_rho) as A'.
  pose proof (proj2 (proj2 (proj2 (sub_subst (CT_super_closed Hct)))) _ _ _ B _ _ smorph_rho) as B'.
  rewrite (bclose_minst D Ws Tas Wss (proj1 HWs) HWss), HlenTms in A', B'.
  split; assumption.
Qed.

Lemma smorph_s1 : smorph (Dms :: []) [] σ1.
Proof.
  intros x l u Hx; destruct (Nat.lt_ge_cases x (length Dms)) as [Hlt|Hge].
  - rewrite lookup_here in Hx by auto.
    assert (x < length Tms1) by (rewrite !length_map in *; unfold rng, entry, bnd in *; lia).
    destruct (nth_error Tms1 x) as [T|] eqn:E; [|apply nth_error_None in E; lia].
    rewrite cons_n_lt by auto; rewrite (nth_error_nth _ _ _ E); exact (static_bnd _ _ _ _ Hx E).
  - rewrite lookup_ge in Hx by auto; discriminate.
Qed.

Lemma static_arg i Ci' Tsi' vsi U1 :
  nth_error vs i = Some (ENew Ci' Tsi' vsi) -> nth_error Uss i = Some U1 ->
  st [] (Some (TEx [] Ci' Tsi')) (Some (subst σ1 U1)).
Proof.
  intros Hv HU; apply nth_error_map_inv in HU as [U0 [HU ->]].
  destruct (nth_error_lt_some vs Tas i _ (eq_sym HTas) Hv) as [T HT].
  destruct (nth_error_lt_some Tas Wss i T (eq_sym HWss) HT) as [Wsi HW].
  destruct (Hargw _ _ _ HT HW) as [Di [Ci [Tsi [Ci2 [Tsi2 [vsi2 [-> [Hv2 [_ Hsd]]]]]]]]].
  rewrite Hv in Hv2; injection Hv2 as <- <- <-.
  pose proof (close_arg_body D Ws Tas Wss (proj1 HWs) HWss static_glen _ _ _ _ _ HT HW) as Hb.
  apply nth_error_map_inv in Hb as [R [HR ER]].
  pose proof (Hargst _ _ _ HR HU) as Hs.
  pose proof (proj2 (proj2 (proj2 (sub_subst (CT_super_closed Hct)))) _ _ _ Hs _ _ smorph_rho) as Hs'.
  cbn [bsubst bmap option_map] in Hs'; rewrite <- ER in Hs'.
  rewrite (close_minst D Ws Tas Wss (proj1 HWs) HWss), HlenTms in Hs'.
  eapply ST_Tran; [apply sd_st; exact Hsd|exact Hs'].
Qed.

Lemma static_result : subst ρ (subst (minst D Tas Tms) U) = subst σ1 Us_.
Proof. rewrite (close_minst D Ws Tas Wss (proj1 HWs) HWss), HlenTms; reflexivity. Qed.

Lemma static_matches :
  matches Ps Tms1 (fun P => subst ρ (ren (shift (osize D Tas)) P)) σ1
          (sift (length Dm) (combine (map (subst ρ) (arg_bodies D Tas)) Uss)).
Proof.
  pose proof (close_matches D Ws Tas Wss (proj1 HWs) HWss (CT_super_closed Hct) Ps Tms Us) as H.
  rewrite HlenTms in H; apply H; [exact HlenP|exact static_tex|exact Hmatch].
Qed.

Lemma rcv_ok : ok_t [] (TEx [] C Ts).
Proof.
  destruct (inv_new (CT_super_closed Hct) _ _ _ _ _ _ _ Hrcv) as [fs [Us0 [Hok _]]]; exact Hok.
Qed.

(** ** R-Invk's call *)

Variables (Dm' : rng) (Us' : list typ) (U' : typ) (Tms' : list typ).
Hypothesis Hmt' : mtype m (C, Ts) (Dm', Us', U').
Hypothesis HlT' : length Tms' = length Dm'.

Local Abbreviation σ' := (cons_n Tms' TVar).

Lemma dyn_sig : sig_sub [] (Dm', Us', U') (Dms, Uss, Us_).
Proof. destruct static_sig as [s' [Hs Hss]]; rewrite (mtype_det _ _ _ Hmt' _ Hs); exact Hss. Qed.

Lemma dyn_len : length Dm' = length Dm /\ length Us' = length vs /\ length Tms' = length Dm.
Proof.
  destruct dyn_sig as [HlD [HlU _]]; rewrite length_map in HlD, HlU.
  unfold rng, entry, bnd in *; repeat split; lia.
Qed.

(** R-Invk's inferred type arguments are equivalent to the closed static
    ones; explicit ones are equal. *)
Lemma tms_equiv :
  matches Ps Tms' (fun P => P) σ' (sift (length Dm') (combine (map rtype vs) Us')) ->
  forall j T1 T2, nth_error Tms1 j = Some T1 -> nth_error Tms' j = Some T2 ->
    st [] (Some T1) (Some T2) /\ st [] (Some T2) (Some T1).
Proof.
  intros Hm2 j T1 T2 H1 H2.
  destruct dyn_len as [HlD [HlU HlT]].
  destruct dyn_sig as [_ [_ [_ [_ [_ [_ HS]]]]]].
  assert (Hj : j < length Dm) by (rewrite <- HlenTms, <- (length_map (subst ρ) Tms);
                                   apply nth_error_Some; congruence).
  destruct (nth_error Ps j) as [[|P]|] eqn:EP.
  - rewrite HlD in Hm2.
    refine (matches_equiv Hct (length Dm) Ps Tms1 Tms' _ (fun P => P) σ1 σ'
              (map (subst ρ) (arg_bodies D Tas)) (map rtype vs) Uss Us' _ _ _ _
              static_matches Hm2 j T1 T2 EP H1 H2).
    + rewrite length_map; auto.
    + intros j0 Hj0; apply cons_n_lt; rewrite length_map; lia.
    + intros j0 Hj0; apply cons_n_lt; lia.
    + intros i R1 U1 HR HU.
      pose proof HR as HR0; rewrite nth_error_map, nth_error_arg_bodies in HR0.
      destruct (nth_error Tas i) as [T|] eqn:HT; [|discriminate].
      destruct (nth_error_lt_some Tas Wss i T (eq_sym HWss) HT) as [Wsi HW].
      destruct (Hargw _ _ _ HT HW) as [Di [Ci [Tsi [Ci' [Tsi' [vsi [-> [Hv [_ Hsd]]]]]]]]].
      rewrite (close_arg_body D Ws Tas Wss (proj1 HWs) HWss static_glen _ _ _ _ _ HT HW) in HR.
      injection HR as <-.
      destruct (nth_error_lt_some Uss Us' i U1 ltac:(rewrite length_map; lia) HU) as [U2 HU2].
      destruct (HS _ _ _ HU HU2) as [S [σa [σb [E1 E2]]]].
      rewrite length_map in E1, E2.
      exists (TEx [] Ci' Tsi'), U2, S, σa, σb; split; [rewrite nth_error_map, Hv; reflexivity|].
      split; [exact HU2|split; [apply SDR_N; exact Hsd|split; assumption]].
  - destruct static_matches as [_ [Hc1 _]]; destruct Hm2 as [_ [Hc2 _]].
    rewrite (Hc1 _ _ _ EP H1), (Hc2 _ _ _ EP H2).
    pose proof (HPs _ _ EP) as Hok; cbn in Hok.
    rewrite closed0_ren, closed0 by auto; split; apply ST_SE, SE_Refl.
  - apply nth_error_None in EP; lia.
Qed.

Hypothesis Heq : forall j T1 T2, nth_error Tms1 j = Some T1 -> nth_error Tms' j = Some T2 ->
  st [] (Some T1) (Some T2) /\ st [] (Some T2) (Some T1).

Lemma s1_equiv : equiv_s σ1 σ'.
Proof.
  destruct dyn_len as [_ [_ HlT]]; apply equiv_cons; [rewrite length_map; lia|exact Heq].
Qed.

Lemma dyn_ok : ok_rng [] Dm' /\ ok_t [Dm'] U' /\ (forall i T, nth_error Us' i = Some T -> ok_t [Dm'] T).
Proof. exact (mtype_ok Hct _ _ _ Hmt' [] I rcv_ok). Qed.

Lemma dyn_arg i Ci' Tsi' vsi V :
  nth_error vs i = Some (ENew Ci' Tsi' vsi) -> nth_error Us' i = Some V ->
  st [] (Some (TEx [] Ci' Tsi')) (Some (subst σ' V)).
Proof.
  intros Hv HV; destruct dyn_len as [_ [HlU _]].
  destruct (nth_error_lt_some Us' Uss i V ltac:(rewrite length_map; lia) HV) as [U1 HU1].
  destruct dyn_sig as [_ [_ [_ [Hargs' _]]]].
  pose proof (Hargs' _ _ _ HU1 HV) as Hs.
  pose proof (proj2 (proj2 (proj2 (sub_subst (CT_super_closed Hct)))) _ _ _ Hs _ _ smorph_s1) as Hs'.
  destruct dyn_ok as [_ [_ HUs']].
  eapply ST_Tran; [exact (static_arg _ _ _ _ _ Hv HU1)|].
  eapply ST_Tran; [exact Hs'|exact (equiv_lift Hct _ _ _ _ (HUs' _ _ HV) s1_equiv)].
Qed.

Lemma dyn_smorph : smorph [Dm'] [] σ'.
Proof.
  intros x l' u' Hx; destruct dyn_len as [HlD _].
  destruct (Nat.lt_ge_cases x (length Dm')) as [Hlt|Hge].
  - rewrite lookup_here in Hx by auto.
    destruct (nth_error_lt_some Dm' Dms x _ ltac:(rewrite length_map; unfold rng, entry, bnd in *; lia) Hx)
      as [[l u] Hs].
    destruct dyn_sig as [_ [_ [_ [_ [Hb _]]]]].
    destruct (Hb _ _ _ _ _ Hs Hx) as [Hl Hu].
    destruct (nth_error_lt_some Dm' Tms' x _ ltac:(unfold rng, entry, bnd in *; lia) Hx) as [T2 HT2].
    destruct (nth_error_lt_some Dm' Tms1 x _ ltac:(rewrite length_map; unfold rng, entry, bnd in *; lia) Hx)
      as [T1 HT1].
    rewrite cons_n_lt by lia; rewrite (nth_error_nth _ _ _ HT2).
    destruct (static_bnd _ _ _ _ Hs HT1) as [Bl Bu]; destruct (Heq _ _ _ HT1 HT2) as [E12 E21].
    destruct dyn_ok as [HD' _]; inversion HD' as [G0 D0 Hokl Hoku _ _]; subst.
    pose proof (proj2 (proj2 (proj2 (sub_subst (CT_super_closed Hct)))) _ _ _ Hl _ _ smorph_s1) as Hl'.
    pose proof (proj2 (proj2 (proj2 (sub_subst (CT_super_closed Hct)))) _ _ _ Hu _ _ smorph_s1) as Hu'.
    split.
    + eapply ST_Tran; [exact (equiv_lift_b Hct _ _ _ _ (Hokl _ _ _ Hx) (equiv_s_sym _ _ s1_equiv))|].
      eapply ST_Tran; [exact Hl'|]; eapply ST_Tran; [exact Bl|exact E12].
    + eapply ST_Tran; [exact E21|]; eapply ST_Tran; [exact Bu|].
      eapply ST_Tran; [exact Hu'|exact (equiv_lift_b Hct _ _ _ _ (Hoku _ _ _ Hx) s1_equiv)].
  - rewrite lookup_ge in Hx by auto; discriminate.
Qed.

Lemma dyn_result : st [] (Some (subst σ' U')) (Some (subst σ1 Us_)).
Proof.
  destruct dyn_sig as [_ [_ [Hr _]]]; destruct dyn_ok as [_ [HU' _]].
  pose proof (proj2 (proj2 (proj2 (sub_subst (CT_super_closed Hct)))) _ _ _ Hr _ _ smorph_s1) as Hr'.
  eapply ST_Tran; [exact (equiv_lift Hct _ _ _ _ HU' (equiv_s_sym _ _ s1_equiv))|exact Hr'].
Qed.

(** The reduct is well typed, with R-Invk's result type. *)
Lemma invk_reduct e0 :
  mbody m (C, Ts) e0 -> (forall j T, nth_error Tms' j = Some T -> ok_t [] T) ->
  (forall i v, nth_error vs i = Some v -> value v) ->
  typing [] [] (evsubst (vs ++ [ENew C Ts vs']) (etsubst σ' e0)) (subst σ' U') [].
Proof.
  intros Hb Hok' Hvals.
  pose proof (CT_super_closed Hct) as Hsc; pose proof (CT_params_closed Hct) as Hpc.
  pose proof rcv_ok as Hrok; destruct dyn_ok as [HDm' [HU' HUs']].
  destruct dyn_len as [HlD [HlU HlT]].
  pose proof (mbody_typing Hct _ _ _ Hb [] Dm' Us' U' Hmt' I Hrok) as Hty; cbn [fst snd] in Hty.
  assert (Hokσ : forall x, lookup [Dm'] x <> None -> ok_t [] (σ' x)).
  { intros x Hx; destruct (Nat.lt_ge_cases x (length Dm')) as [Hlt|Hge].
    - assert (Hx' : exists e, nth_error Dm' x = Some e)
        by (destruct (nth_error Dm' x) eqn:E; eauto; apply nth_error_None in E; lia).
      destruct Hx' as [e He].
      destruct (nth_error_lt_some Dm' Tms' x e ltac:(unfold rng, entry, bnd in *; lia) He) as [T HT].
      rewrite cons_n_lt by lia; rewrite (nth_error_nth _ _ _ HT); eauto.
    - rewrite lookup_ge in Hx by auto; simpl in Hx; congruence. }
  pose proof (wfs_intro Hsc _ _ _ dyn_smorph Hokσ I) as Hw.
  destruct (typing_subst_ok Hct _ _ _ _ _ Hty [] σ') as [T' [Ds' [τ [Hty' [_ [_ [_ [_ Hnil]]]]]]]].
  - intros n T Hn; destruct (Nat.lt_ge_cases n (length Us')) as [Hlt|Hge].
    + rewrite nth_error_app1 in Hn by auto; eauto.
    + rewrite nth_error_app2 in Hn by auto.
      destruct (n - length Us') as [|k]; cbn in Hn; [|destruct k; discriminate].
      injection Hn as <-; exact (ok_t_ren Hsc Hpc _ _ _ _ Hrok (rmorph_shift Dm' [])).
  - exact dyn_smorph.
  - exact Hokσ.
  - exact I.
  - destruct (Hnil eq_refl) as [-> ->].
    apply (typing_evsubst_st _ _ _ _ _ _ _ Hty').
    intros n V Hn; rewrite nth_error_map in Hn.
    destruct (nth_error (Us' ++ [ren (shift (length Dm')) (TEx [] C Ts)]) n) as [V0|] eqn:E;
      [|discriminate]; injection Hn as <-.
    destruct (Nat.lt_ge_cases n (length Us')) as [Hlt|Hge].
    + rewrite nth_error_app1 in E by auto.
      rewrite app_nth1 by lia.
      destruct (nth_error vs n) as [v|] eqn:Ev; [|apply nth_error_None in Ev; lia].
      rewrite (nth_error_nth _ _ _ Ev).
      destruct (value_inv _ (Hvals _ _ Ev)) as [Ci' [Tsi' [vsi [-> _]]]].
      destruct (nth_error_lt_some vs Tas n _ (eq_sym HTas) Ev) as [Ta HTa].
      exists (TEx [] Ci' Tsi'); split; [exact (value_rtype Hct _ _ _ _ _ _ (Hargs _ _ _ Ev HTa))|].
      split; [exact (dyn_arg _ _ _ _ _ Ev E)|].
      exact (proj1 (ok_subst Hsc Hpc) _ _ (HUs' _ _ E) _ _ Hw).
    + rewrite nth_error_app2 in E by auto.
      destruct (n - length Us') as [|k] eqn:Ek; cbn in E; [|destruct k; discriminate].
      injection E as <-.
      rewrite app_nth2 by lia; replace (n - length vs) with 0 by lia; cbn [nth].
      change (TEx [] C (map (ren (upren 0 (shift (length Dm')))) Ts))
        with (ren (shift (length Dm')) (TEx [] C Ts)).
      rewrite closed0_ren, closed0 by exact Hrok.
      exists (TEx [] C Ts); split; [exact (value_rtype Hct _ _ _ _ _ _ Hrcv)|].
      split; [apply ST_SE, SE_Refl|exact Hrok].
Qed.

End Invk.

(** The witnesses for a call's receiver and arguments, when all are values. *)
Lemma invk_wits (Hct : CT_ok) C Ts vs' D C0 Ts0 vs Tas :
  typing [] [] (ENew C Ts vs') (TEx D C0 Ts0) [] ->
  length Tas = length vs ->
  (forall i ei Ti, nth_error vs i = Some ei -> nth_error Tas i = Some Ti -> typing [] [] ei Ti []) ->
  (forall i v, nth_error vs i = Some v -> value v) ->
  exists Ws Wss, cwits D Ws /\ sd [] (C, Ts) (C0, map (subst (pack Ws 0)) Ts0) /\
    length Wss = length Tas /\
    (forall i T Wsi, nth_error Tas i = Some T -> nth_error Wss i = Some Wsi ->
      exists Di Ci Tsi Ci' Tsi' vsi, T = TEx Di Ci Tsi /\
        nth_error vs i = Some (ENew Ci' Tsi' vsi) /\ cwits Di Wsi /\
        sd [] (Ci', Tsi') (Ci, map (subst (pack Wsi 0)) Tsi)).
Proof.
  intros Hr Hl Hargs Hv.
  destruct (value_typing Hct _ _ _ _ _ _ Hr) as [_ [D' [C' [Us [Ws [E [HlW [Hb Hsd]]]]]]]].
  injection E as <- <- <-.
  destruct (list_choice (fun i T Wsi => exists Di Ci Tsi Ci' Tsi' vsi, T = TEx Di Ci Tsi /\
        nth_error vs i = Some (ENew Ci' Tsi' vsi) /\ cwits Di Wsi /\
        sd [] (Ci', Tsi') (Ci, map (subst (pack Wsi 0)) Tsi)) Tas) as [Wss [HlWss HW]].
  - intros i T HT; destruct (nth_error_lt_some Tas vs i T Hl HT) as [v Hvi].
    destruct (value_inv _ (Hv _ _ Hvi)) as [Ci' [Tsi' [vsi [-> _]]]].
    destruct (value_typing Hct _ _ _ _ _ _ (Hargs _ _ _ Hvi HT))
      as [_ [Di [Ci [Tsi [Wsi [-> [HlWi [Hbi Hsdi]]]]]]]].
    exists Wsi, Di, Ci, Tsi, Ci', Tsi', vsi; split; [reflexivity|].
    split; [exact Hvi|split; [split; auto|exact Hsdi]].
  - exists Ws, Wss; split; [split; auto|split; [exact Hsd|split; [exact HlWss|exact HW]]].
Qed.

(** Subject reduction, case R-Invk: the reduct has R-Invk's result type,
    a subtype of T-Invk's result type with the output context closed. *)
Lemma invk_sr (Hct : CT_ok) C Ts vs' m Ps vs e0 Dm' Us' U' Tms' D C0 Ts0 Dm Us U Tas Tms :
  invk_prem [] [] (ENew C Ts vs') m Ps vs D C0 Ts0 Dm Us U Tas Tms ->
  (forall i v, nth_error vs i = Some v -> value v) ->
  mbody m (C, Ts) e0 -> mtype m (C, Ts) (Dm', Us', U') ->
  length Tms' = length Dm' ->
  (forall j T, nth_error Tms' j = Some T -> ok_t [] T) ->
  matches Ps Tms' (fun P => P) (cons_n Tms' TVar) (sift (length Dm') (combine (map rtype vs) Us')) ->
  exists ρ, smorph (out D Tas ++ []) [] ρ /\
    typing [] [] (evsubst (vs ++ [ENew C Ts vs']) (etsubst (cons_n Tms' TVar) e0))
      (subst (cons_n Tms' TVar) U') [] /\
    st [] (Some (subst (cons_n Tms' TVar) U')) (Some (subst ρ (subst (minst D Tas Tms) U))).
Proof.
  intros [Hr [Hmt [HPs [HlP [HlT [HTas [HUs [Hargs [Hmatch [Hargst Hbnd]]]]]]]]]]
    Hvals Hb Hmt' HlT' Hok' Hm'.
  destruct (invk_wits Hct _ _ _ _ _ _ _ _ Hr HTas Hargs Hvals) as [Ws [Wss [HWs [Hsdr [HWss Hargw]]]]].
  assert (Heq := tms_equiv Hct C Ts m Ps vs D C0 Ts0 Dm Us U Tas Tms Ws Wss Hmt HPs HlP HlT HTas HUs
                  Hmatch HWs Hsdr HWss Hargw Dm' Us' U' Tms' Hmt' HlT' Hm').
  exists (close_out Ws Tas Wss); split; [|split].
  - eapply smorph_rho with (Tas := Tas) (Ws := Ws) (Wss := Wss) (D := D); eauto.
  - eapply invk_reduct with (D := D) (C0 := C0) (Ts0 := Ts0) (Dm := Dm) (Us := Us) (U := U) (Tas := Tas) (Tms := Tms) (Ws := Ws) (Wss := Wss); eauto.
  - rewrite (static_result D Dm U Tas Tms Ws Wss HlT HWs HWss).
    eapply dyn_result with (D := D) (C0 := C0) (Ts0 := Ts0) (Dm := Dm) (Us := Us) (U := U) (Tas := Tas) (Tms := Tms) (Ws := Ws) (Wss := Wss); eauto.
Qed.
