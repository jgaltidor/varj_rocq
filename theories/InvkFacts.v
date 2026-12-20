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

(** ** Pinned variables *)

Lemma keep_pinned n U j : keep n U = true -> j < n -> occurs j U = true -> pinned j U = true.
Proof.
  intros Hk Hj Ho; unfold keep in Hk; rewrite forallb_forall in Hk.
  specialize (Hk j (proj2 (in_seq n 0 j) ltac:(lia))); rewrite Ho in Hk; exact Hk.
Qed.

Lemma pinned_occurs j U : pinned j U = true -> occurs j U = true.
Proof.
  destruct U as [x|D C Ts]; intros H; [cbn in H; discriminate H|].
  cbn [pinned] in H; apply existsb_exists in H as [[v X] [Hin Hp]]; cbn [fst snd] in Hp.
  apply andb_true_iff in Hp as [_ Hx]; cbn [occurs]; apply orb_true_iff; right.
  apply existsb_exists; exists X; split; [exact (in_combine_r _ _ _ _ Hin)|].
  rewrite Nat.add_comm; apply is_var_occurs; exact Hx.
Qed.

Lemma pinned_body j U : pinned j U = true -> occurs (glen U + j) (body U) = true.
Proof.
  destruct U as [x|D C Ts]; intros H; [cbn in H; discriminate H|].
  change (glen (TEx D C Ts)) with (length D); cbn [body occurs existsb orb length].
  cbn [pinned] in H; apply existsb_exists in H as [[v X] [Hin Hp]]; cbn [fst snd] in Hp.
  apply andb_true_iff in Hp as [_ Hx]; apply existsb_exists; exists X.
  split; [exact (in_combine_r _ _ _ _ Hin)|].
  rewrite Nat.add_0_r; apply is_var_occurs; exact Hx.
Qed.

Lemma pinned_subst_up n ζ j U : j < n -> pinned j (subst (up n ζ) U) = pinned j U.
Proof.
  intros Hj; destruct U as [y|D C Ts].
  - cbn [subst]; destruct (Nat.ltb_spec y n).
    + rewrite up_lt by auto; reflexivity.
    + rewrite up_ge by auto; change (pinned j (TVar y)) with false.
      destruct (pinned j (ren (shift n) (ζ (y - n)))) eqn:E; [|reflexivity].
      apply pinned_occurs in E; rewrite occurs_ren_miss in E; [discriminate E|].
      intros i; unfold shift; lia.
  - apply pinned_fixes, fixes_up_lt; exact Hj.
Qed.

(** A variable pinned in ∃Δ.C<X̄> is one of the X̄, at an invariant parameter. *)
Lemma pinned_inv j D C Xs : pinned j (TEx D C Xs) = true ->
  exists k, nth_error (VT C) k = Some Inv /\ nth_error Xs k = Some (TVar (length D + j)).
Proof.
  cbn [pinned]; intros H; apply existsb_exists in H as [[v X] [Hin Hp]]; cbn [fst snd] in Hp.
  apply andb_true_iff in Hp as [Hv Hx]; apply In_combine_nth in Hin as [k [Hk1 Hk2]].
  exists k; destruct v; cbn in Hv; try discriminate Hv; split; [exact Hk1|].
  destruct X as [y|]; cbn in Hx; [|discriminate Hx].
  apply Nat.eqb_eq in Hx; subst y; exact Hk2.
Qed.

Lemma subst_pack_up Ws n σ : length Ws = n ->
  forall t, subst (pack Ws 0) (subst (up n σ) t) = subst (cons_n Ws σ) t.
Proof.
  intros Hn t; rewrite subst_subst; apply subst_ext; intros x.
  destruct (Nat.ltb_spec x n).
  - rewrite up_lt by auto; cbn [subst].
    unfold pack, cons_n; destruct (Nat.ltb_spec x (length Ws)); [reflexivity|lia].
  - rewrite up_ge by auto; rewrite subst_ren.
    unfold cons_n; destruct (Nat.ltb_spec x (length Ws)); [lia|]; rewrite Hn.
    rewrite <- (subst_var (σ (x - n))) at 2; apply subst_ext; intros i.
    unfold pack, shift; destruct (Nat.ltb_spec (n + i) (length Ws)); [lia|]; f_equal; lia.
Qed.

Lemma pack_shift Ws n t : n = length Ws -> subst (pack Ws 0) (ren (shift n) t) = t.
Proof.
  intros ->; rewrite subst_ren; rewrite <- (subst_var t) at 2; apply subst_ext; intros i.
  unfold pack, shift; destruct (Nat.ltb_spec (length Ws + i) (length Ws)); [lia|]; f_equal; lia.
Qed.

Lemma vsub_inv G T U : vsub G Inv T U -> st G (Some T) (Some U) /\ st G (Some U) (Some T).
Proof. intros H; inversion H; subst; auto. Qed.

Section WellformedWits.

Hypothesis Hct : CT_ok.

Lemma ok_ex_args G C Ts : ok_t G (TEx [] C Ts) -> forall k T, nth_error Ts k = Some T -> ok_t G T.
Proof.
  intros H k T Hk; inversion H as [|G0 D0 C0 Ts0 _ HN]; subst.
  inversion HN as [G1|G1 C1 Ts1 cd HC Hlen Hok _]; subst; [destruct k; discriminate|].
  rewrite <- (ren_id T); exact (ok_t_ren (CT_super_closed Hct) (CT_params_closed Hct) _ _ _ _ (Hok _ _ Hk) (rmorph_nil_group G)).
Qed.

(** ≺: from a well-formed class type reaches its target class at
    well-formed arguments, each related to the target's by the class's
    variance. *)
Lemma sd_wit G N N' : sd G N N' -> G = [] -> ok_t [] (TEx [] (fst N) (snd N)) ->
  exists Ws, (forall k W, nth_error Ws k = Some W -> ok_t [] W) /\
    length Ws = length (VT (fst N')) /\
    forall k v W V, nth_error (VT (fst N')) k = Some v -> nth_error Ws k = Some W ->
      nth_error (snd N') k = Some V -> vsub [] v W V.
Proof.
  induction 1 as [G C Ts D Us cd HC HCD Hlen Hsd IH | G C Ts Us Hl1 Hl2 Hv];
    intros -> Hok; cbn [fst snd] in *.
  - apply IH; auto; unfold nsubst; cbn [fst snd].
    exact (ok_super Hct _ _ _ _ Hok HC I).
  - exists Ts; split; [exact (ok_ex_args _ _ _ Hok)|split; [exact Hl1|exact Hv]].
Qed.

End WellformedWits.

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

(** ** Progress: R-Invk's premises can be met *)

(** An inferred method type variable is pinned in a kept declared type. *)
Lemma static_pin j : nth_error Ps j = Some PInfer ->
  exists i U0, nth_error Us i = Some U0 /\ keep (length Dm) U0 = true /\ pinned j U0 = true.
Proof.
  intros Hj; destruct Hmatch as [H1 _].
  destruct (H1 j Hj) as [R [U0 [Hin Hocc]]].
  apply In_sift in Hin as [i [_ [HU Hk]]].
  assert (Hjn : j < length Dm) by (rewrite <- HlenP; apply nth_error_Some; congruence).
  exists i, U0; split; [exact HU|split; [exact Hk|]].
  exact (keep_pinned _ _ _ Hk Hjn (occurs_body _ _ Hocc)).
Qed.

(** Each closed inferred type argument is equivalent to a well-formed one:
    the argument's runtime class reaches the pinning class at well-formed
    arguments, and at an invariant parameter ≺: forces equivalence. *)
Lemma infer_wit j T1 : nth_error Ps j = Some PInfer -> nth_error Tms1 j = Some T1 ->
  exists W, ok_t [] W /\ st [] (Some T1) (Some W) /\ st [] (Some W) (Some T1).
Proof.
  intros Hj HT1.
  assert (Hjn : j < length Dm) by (rewrite <- HlenP; apply nth_error_Some; congruence).
  destruct (static_pin j Hj) as [i [U0 [HU0 [_ Hpin]]]].
  destruct (nth_error_lt_some Us vs i U0 HUs HU0) as [v Hv].
  destruct (nth_error_lt_some vs Tas i v (eq_sym HTas) Hv) as [Ta HTa].
  destruct (nth_error_lt_some Tas Wss i Ta (eq_sym HWss) HTa) as [Wsi HW].
  destruct (Hargw _ _ _ HTa HW) as [Di [Ci [Tsi [Ci' [Tsi' [vsi [-> [Hv' _]]]]]]]].
  rewrite Hv in Hv'; injection Hv' as ->.
  assert (HU1 : nth_error Uss i = Some (subst (up (length Dm) (pack Ws 0)) U0))
    by (rewrite nth_error_map, HU0; reflexivity).
  pose proof (static_arg _ _ _ _ _ Hv HU1) as Hst.
  rewrite <- (pinned_subst_up (length Dm) (pack Ws 0) j U0 Hjn) in Hpin.
  revert Hst Hpin; destruct (subst (up (length Dm) (pack Ws 0)) U0) as [y|Du Cu Xs];
    intros Hst Hpin; [cbn in Hpin; discriminate Hpin|].
  destruct (pinned_inv _ _ _ _ Hpin) as [k [Hk HXk]].
  rewrite subst_TEx in Hst.
  destruct (st_value (CT_super_closed Hct) Hct [] _ _ _ _ _ ubok_nil Hst) as [Wsx [HlWx [_ Hq]]].
  rewrite length_map in HlWx.
  assert (HXk' : nth_error (map (subst (pack Wsx 0)) (map (subst (up (length Du) σ1)) Xs)) k
                 = Some T1).
  { rewrite !nth_error_map, HXk; cbn [option_map subst]; f_equal.
    rewrite up_ge by lia; replace (length Du + j - length Du) with j by lia.
    rewrite cons_n_lt by (rewrite length_map, HlenTms; lia).
    rewrite (nth_error_nth _ _ _ HT1); apply pack_shift; unfold rng, entry, bnd in *; lia. }
  destruct (inv_new (CT_super_closed Hct) _ _ _ _ _ _ _ (Hargs i _ _ Hv HTa))
    as [fs [Us0 [Hok _]]].
  destruct Hq as [Eq|Hsd].
  - injection Eq as -> ->.
    exists T1; split; [exact (ok_ex_args Hct _ _ _ Hok _ _ HXk')|split; apply ST_SE, SE_Refl].
  - destruct (sd_wit Hct _ _ _ Hsd eq_refl Hok) as [Wk [HokW [HlW Hvs]]]; cbn [fst snd] in HlW, Hvs.
    destruct (nth_error_lt_some (VT Cu) Wk k Inv (eq_sym HlW) Hk) as [W HW'].
    destruct (vsub_inv _ _ _ (Hvs _ _ _ _ Hk HW' HXk')) as [A B].
    exists W; split; [exact (HokW _ _ HW')|split; assumption].
Qed.

(** R-Invk's type arguments: well formed, the explicit ones as given, and
    each equivalent to the closed static one. *)
Lemma choose_tms : exists Tms2, length Tms2 = length Tms /\
  forall j T1 T2, nth_error Tms1 j = Some T1 -> nth_error Tms2 j = Some T2 ->
    ok_t [] T2 /\ (forall P, nth_error Ps j = Some (PTyp P) -> T2 = P) /\
    st [] (Some T1) (Some T2) /\ st [] (Some T2) (Some T1).
Proof.
  destruct (list_choice (fun j T1 T2 => ok_t [] T2 /\
              (forall P, nth_error Ps j = Some (PTyp P) -> T2 = P) /\
              st [] (Some T1) (Some T2) /\ st [] (Some T2) (Some T1)) Tms1) as [Tms2 [Hl H]].
  - intros j T1 HT1.
    assert (Hjn : j < length Ps).
    { rewrite HlenP, <- HlenTms, <- (length_map (subst ρ) Tms); apply nth_error_Some; congruence. }
    destruct (nth_error Ps j) as [[|P]|] eqn:EP; [| |apply nth_error_None in EP; lia].
    + destruct (infer_wit j T1 EP HT1) as [W [HokW [A B]]].
      exists W; split; [exact HokW|split; [intros P E; discriminate E|split; assumption]].
    + exists P; pose proof (HPs _ _ EP) as HokP; cbn [ok_p] in HokP.
      apply nth_error_map_inv in HT1 as [T0 [HT0 ->]].
      destruct Hmatch as [_ [Hc2 _]]; rewrite (Hc2 _ _ _ EP HT0).
      rewrite (closed0_ren P), (closed0 P) by exact HokP.
      split; [exact HokP|split; [intros P' E; injection E as ->; reflexivity|]].
      split; apply ST_SE, SE_Refl.
  - exists Tms2; split; [rewrite Hl, length_map; reflexivity|exact H].
Qed.

(** Match clause 1 for R-Invk's call: the pinning declared type, seen in
    the runtime signature, is still kept and still pins the variable. *)
Lemma dyn_match1 j : nth_error Ps j = Some PInfer ->
  exists R U0, In (R, U0) (sift (length Dm') (combine (map rtype vs) Us')) /\
    occurs (glen U0 + j) (body U0) = true.
Proof.
  intros Hj; destruct dyn_sig as [HlD [HlU [_ [_ [_ [_ HS]]]]]].
  rewrite length_map in HlD, HlU.
  assert (Hjn : j < length Dm) by (rewrite <- HlenP; apply nth_error_Some; congruence).
  destruct (static_pin j Hj) as [i [U0 [HU0 [Hk Hpin]]]].
  destruct (nth_error_lt_some Us Us' i U0 ltac:(unfold rng, entry, bnd in *; lia) HU0) as [U2 HU2].
  destruct (nth_error_lt_some Us' vs i U2 ltac:(unfold rng, entry, bnd in *; lia) HU2) as [v Hv].
  assert (HU1 : nth_error Uss i = Some (subst (up (length Dm) (pack Ws 0)) U0))
    by (rewrite nth_error_map, HU0; reflexivity).
  destruct (HS _ _ _ HU1 HU2) as [S [σa [σb [E1 E2]]]]; rewrite length_map in E1, E2.
  exists (rtype v), U2; split.
  - apply In_sift; exists i; split; [rewrite nth_error_map, Hv; reflexivity|split; [exact HU2|]].
    unfold rng, entry, bnd in *; rewrite HlD, E2, keep_subst, <- (keep_subst _ σa), <- E1, keep_subst.
    exact Hk.
  - apply pinned_body; rewrite E2, pinned_subst_up by lia.
    rewrite <- (pinned_subst_up (length Dm) σa) by lia; rewrite <- E1, pinned_subst_up by lia.
    exact Hpin.
Qed.

(** Match clause 3 for R-Invk's call, from [dyn_arg]. *)
Lemma dyn_match3 : (forall i v, nth_error vs i = Some v -> value v) ->
  forall R U0, In (R, U0) (sift (length Dm') (combine (map rtype vs) Us')) ->
  exists Ts', length Ts' = glen U0 /\ sdr [] R (subst (cons_n Ts' σ') (body U0)).
Proof.
  intros Hvals R U0 Hin; apply In_sift in Hin as [i [HR [HU Hk]]].
  apply nth_error_map_inv in HR as [v [Hv ->]].
  destruct (value_inv _ (Hvals _ _ Hv)) as [Ci' [Tsi' [vsi [-> _]]]]; cbn [rtype].
  pose proof (dyn_arg _ _ _ _ _ Hv HU) as Hst.
  destruct (nth_error_lt_some vs Tas i _ (eq_sym HTas) Hv) as [Ta HTa].
  destruct (inv_new (CT_super_closed Hct) _ _ _ _ _ _ _ (Hargs _ _ _ Hv HTa)) as [fs [Us0 [Hok _]]].
  destruct U0 as [y|Du Cu Xs].
  - exfalso; destruct dyn_len as [HlD _].
    destruct (Nat.ltb_spec y (length Dm')) as [Hy|Hy];
      [rewrite keep_var_lt in Hk by exact Hy; discriminate Hk|].
    cbn [subst] in Hst; rewrite cons_n_ge in Hst by lia.
    destruct (st_nil_var _ _ _ Hst eq_refl) as [E|E]; discriminate E.
  - rewrite subst_TEx in Hst.
    destruct (st_value (CT_super_closed Hct) Hct [] _ _ _ _ _ ubok_nil Hst) as [Wsx [HlWx [_ Hq]]].
    rewrite length_map in HlWx.
    exists Wsx; split; [exact HlWx|].
    cbn [body]; rewrite subst_TEx; cbn [map length].
    rewrite (map_ext (subst (up 0 (cons_n Wsx σ'))) (subst (cons_n Wsx σ')))
      by (intros t; apply subst_ext; intros x; apply up_0).
    rewrite map_map, (map_ext _ _ (subst_pack_up Wsx (length Du) σ' HlWx)) in Hq.
    destruct Hq as [Eq|Hsd].
    + injection Eq as E1 E2; subst Ci'; rewrite <- E2.
      apply SDR_N, sd_refl; exact (ok_ex_arity (CT_Object Hct) _ _ _ _ Hok).
    + apply SDR_N; exact Hsd.
Qed.

End Invk.

(** The witnesses for a call's receiver and arguments, when all are values.
    T-Invk opened the receiver's type ∃D.C0<Ts0> and each argument's type
    ∃Dᵢ.Cᵢ<Tsᵢ>.  A value [new C<Ts>(...)] has the runtime type ∃∅.C<Ts>,
    so ∃∅.C<Ts> <: ∃D.C0<Ts0>, and inverting that subtyping
    ([value_typing], from [st_value]) gives types Ws for D's variables,
    within D's bounds ([cwits]), with C<Ts> ≺: [Ws/D]C0<Ts0>; likewise Wssᵢ
    for each argument.  [close_out Ws Tas Wss] then closes T-Invk's output
    context: it replaces each opened variable by its witness. *)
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
    a subtype of T-Invk's result type with the output context closed.

    The two sides look up the method in different classes: T-Invk in the
    receiver's static class C0, with type arguments Tms it inferred with
    the receiver's and arguments' groups opened, and R-Invk in the runtime
    class C, with type arguments Tms' it inferred from the values.  The
    proof brings them together:
    1. [invk_wits] finds the witnesses Ws and Wss, and ρ := [close_out]
       closes the static call: [smorph_rho] says ρ keeps the opened
       variables within their bounds, and the [static_*] lemmas give the
       closed static call's facts.  R-Invk's signature, from C, specializes
       the closed static one, from C0 ([static_sig], by [sd_mtype]):
       parameter types may be supertypes and the result type a subtype
       ([sig_sub]).
    2. [tms_equiv] shows that R-Invk's type arguments Tms' are equivalent
       to the closed static ones (ρ applied to Tms), using
       [matches_equiv]: both inferences must agree at each pinned
       variable.  This is the step that needs sift's pinning (gaps 1 and
       7 in [docs/references.md]).
    3. [invk_reduct] types the reduct: the method body is well typed in
       its class ([mbody_typing], from W-Meth), and substituting Tms' for
       the method's type variables ([typing_subst_ok]; Tms' is well formed
       by R-Invk's premise, gap 8) and the values for the parameters and
       [this] ([typing_evsubst_st]) keeps it typed, at R-Invk's result
       type.
    4. [static_result] and [dyn_result] relate that result type to T-Invk's
       result type closed by ρ, through [sig_sub] and the equivalence of
       step 2. *)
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

(** Progress, case R-Invk: a call on values reduces.

    R-Invk's premises have to be met: the method has a body and a type in
    the runtime class C, and there are type arguments Tms2, well formed,
    that satisfy match for the runtime call.
    1. As in [invk_sr], [invk_wits] closes the static call, and
       [static_sig] finds the method's signature in C, which specializes
       the closed static one; [mtype_mbody] gives its body.
    2. [choose_tms] chooses Tms2.  An explicit type argument is taken as
       given.  An inferred one is pinned in some kept argument type
       ([static_pin]); the argument's runtime class reaches the pinning
       class at well-formed type arguments, and at the invariant parameter
       ≺: makes the closed static type argument equivalent to one of them
       ([infer_wit], by [sd_wit]).  That well-formed type is Tms2's entry.
       Without R-Invk's well-formedness premise (deviation 10) any
       equivalent type would do; with it, this choice is what makes
       progress hold (gap 8).
    3. Match's three clauses for the runtime call: each inferred variable
       still occurs in a kept argument type ([dyn_match1]: sift's choice and
       pinning carry over to the runtime signature), explicit type
       arguments are as given (from [choose_tms]), and each kept
       argument's runtime type ≺: the instantiated parameter type
       ([dyn_match3]). *)
Lemma invk_progress (Hct : CT_ok) C Ts vs' m Ps vs D C0 Ts0 Dm Us U Tas Tms :
  invk_prem [] [] (ENew C Ts vs') m Ps vs D C0 Ts0 Dm Us U Tas Tms ->
  (forall j v, nth_error vs' j = Some v -> value v) ->
  (forall i v, nth_error vs i = Some v -> value v) ->
  exists e', step (EInvk (ENew C Ts vs') m Ps vs) e'.
Proof.
  intros [Hr [Hmt [HPs [HlP [HlT [HTas [HUs [Hargs [Hmatch [Hargst Hbnd]]]]]]]]]] Hvs' Hvals.
  destruct (invk_wits Hct _ _ _ _ _ _ _ _ Hr HTas Hargs Hvals) as [Ws [Wss [HWs [Hsdr [HWss Hargw]]]]].
  destruct (static_sig Hct C Ts m C0 Ts0 Dm Us U Ws Hmt Hsdr) as [[[Dm' Us'] U'] [Hmt' Hss]].
  pose proof Hss as [HlD [HlU _]]; rewrite length_map in HlD, HlU.
  destruct (mtype_mbody _ _ _ Hmt') as [e0 Hb].
  assert (Hch : exists Tms2, length Tms2 = length Tms /\
    forall j T1 T2, nth_error (map (subst (close_out Ws Tas Wss)) Tms) j = Some T1 ->
      nth_error Tms2 j = Some T2 ->
      ok_t [] T2 /\ (forall P, nth_error Ps j = Some (PTyp P) -> T2 = P) /\
      st [] (Some T1) (Some T2) /\ st [] (Some T2) (Some T1))
    by (eapply choose_tms with (Dm' := Dm) (Tms' := Tms); eauto).
  destruct Hch as [Tms2 [HlT2 HT2]].
  assert (Heq : forall j T1 T2, nth_error (map (subst (close_out Ws Tas Wss)) Tms) j = Some T1 ->
            nth_error Tms2 j = Some T2 ->
            st [] (Some T1) (Some T2) /\ st [] (Some T2) (Some T1))
    by (intros j T1 T2 H1 H2; destruct (HT2 _ _ _ H1 H2) as [_ [_ ?]]; assumption).
  assert (HlT' : length Tms2 = length Dm') by (unfold rng, entry, bnd in *; lia).
  assert (Hsome : forall j T, nth_error Tms2 j = Some T ->
            exists T1, nth_error (map (subst (close_out Ws Tas Wss)) Tms) j = Some T1)
    by (intros j T HT; apply (nth_error_lt_some Tms2 _ j T); [rewrite length_map; auto|exact HT]).
  exists (evsubst (vs ++ [ENew C Ts vs']) (etsubst (cons_n Tms2 TVar) e0)).
  eapply R_Invk; [exact Hvs'|exact Hvals|exact Hb|exact Hmt'| | | | |].
  - unfold rng, entry, bnd in *; lia.
  - unfold rng, entry, bnd in *; lia.
  - exact HlT'.
  - intros j T HT; destruct (Hsome _ _ HT) as [T1 HT1]; exact (proj1 (HT2 _ _ _ HT1 HT)).
  - split; [|split].
    + intros j Hj.
      exact (dyn_match1 Hct C Ts m Ps vs D C0 Ts0 Dm Us U Tas Tms Ws Wss Hmt HlP HlT HTas HUs Hmatch
               Hsdr HWss Dm' Us' U' Tms2 Hmt' HlT' j Hj).
    + intros i P T HP HT; destruct (Hsome _ _ HT) as [T1 HT1].
      exact (proj1 (proj2 (HT2 _ _ _ HT1 HT)) P HP).
    + intros R U0 Hin.
      eapply (dyn_match3 Hct C Ts vs' m Ps vs D C0 Ts0 Dm Us U Tas Tms Ws Wss); eauto.
Qed.
