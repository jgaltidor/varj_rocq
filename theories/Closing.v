(** * Closing T-Invk's output context

    In the empty context, a method call's receiver and arguments that are
    values have types ∃Δ.N whose groups have witnesses within their bounds
    ([value_typing]).  [close_out] sends each variable of T-Invk's output
    context to its witness, so it is a substitution from that context to
    the empty one ([smorph_close]).  It turns the call's types into closed
    ones ([close_minst], [subst_close_arg]) and the static match into a
    closed one ([close_matches]) that [matches_equiv] can compare with
    R-Invk's. *)

From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Variance Subtyping SubtypingFacts Lookup
  Wellform WellformFacts UBound WellformSubst Typing TypingFacts ClassTableFacts
  TypingSubst MatchFacts Inversion.

(** Witnesses, in the empty context, for a group [D]. *)
Definition cwits (D : rng) (Ws : list typ) : Prop :=
  length Ws = length D /\
  forall i l u W, nth_error D i = Some (l, u) -> nth_error Ws i = Some W ->
    st [] (bsubst (pack Ws 0) l) (Some W) /\ st [] (Some W) (bsubst (pack Ws 0) u).

(** The arguments' witnesses [Wss], placed like the argument groups. *)
Fixpoint awit (Tas : list typ) (Wss : list (list typ)) (x : nat) : typ :=
  match Tas, Wss with
  | _ :: Tas', Ws :: Wss' =>
      if x <? args_size Tas' then awit Tas' Wss' x else pack Ws 0 (x - args_size Tas')
  | _, _ => TVar 0
  end.

(** The receiver's witnesses [Ws], then nothing: the context is empty. *)
Definition close_out (Ws : list typ) (Tas : list typ) (Wss : list (list typ)) (x : nat) : typ :=
  if x <? args_size Tas then awit Tas Wss x else pack Ws 0 (x - args_size Tas).

Lemma cons_n_lt Ts σ i : i < length Ts -> cons_n Ts σ i = nth i Ts (TVar 0).
Proof. intros H; unfold cons_n; destruct (Nat.ltb_spec i (length Ts)); [reflexivity|lia]. Qed.

Lemma cons_n_ge Ts σ i : length Ts <= i -> cons_n Ts σ i = σ (i - length Ts).
Proof. intros H; unfold cons_n; destruct (Nat.ltb_spec i (length Ts)); [lia|reflexivity]. Qed.

Lemma pack_nth Ws k i W : nth_error Ws i = Some W -> pack Ws k i = W.
Proof.
  intros H; unfold pack; destruct (Nat.ltb_spec i (length Ws)).
  - apply nth_error_nth; exact H.
  - apply nth_error_None in H0; congruence.
Qed.

Lemma awit_arg Tas : forall Wss i T Wsi j, length Wss = length Tas ->
  nth_error Tas i = Some T -> nth_error Wss i = Some Wsi -> j < grp_len T ->
  awit Tas Wss (args_size (skipn (S i) Tas) + j) = pack Wsi 0 j.
Proof.
  induction Tas as [|T0 Tas IH]; intros [|Ws0 Wss] i T Wsi j Hlen Hi HW Hj; try discriminate.
  - destruct i; discriminate.
  - injection Hlen as Hlen; cbn [awit]; destruct i as [|i]; simpl in Hi, HW.
    + change (skipn 1 (T0 :: Tas)) with Tas.
      injection Hi as ->; injection HW as ->.
      destruct (Nat.ltb_spec (args_size Tas + j) (args_size Tas)); [lia|].
      f_equal; lia.
    + change (skipn (S (S i)) (T0 :: Tas)) with (skipn (S i) Tas).
      assert (Hl : i < length Tas) by (apply nth_error_Some; congruence).
      pose proof (args_size_skipn i Tas Hl) as Hs.
      rewrite (nth_error_nth Tas i (TVar 0) Hi) in Hs.
      destruct (Nat.ltb_spec (args_size (skipn (S i) Tas) + j) (args_size Tas)); [|lia].
      eapply IH; eauto.
Qed.

Lemma subst_ex_nil σ C Ts : subst σ (TEx [] C Ts) = TEx [] C (map (subst σ) Ts).
Proof.
  rewrite subst_TEx; cbn [map length]; f_equal.
  apply map_ext; intros; apply subst_ext, up_0.
Qed.

Section Close.

Variables (D : rng) (Ws : list typ) (Tas : list typ) (Wss : list (list typ)).
Hypothesis HWs : length Ws = length D.
Hypothesis HWss : length Wss = length Tas.
Hypothesis Hgl : forall i T Wsi, nth_error Tas i = Some T -> nth_error Wss i = Some Wsi ->
  length Wsi = grp_len T.

Local Abbreviation ρ := (close_out Ws Tas Wss).

Lemma close_rcv x : ρ (place_rcv D Tas x) = pack Ws 0 x.
Proof.
  rewrite place_rcv_shift; unfold close_out.
  destruct (Nat.ltb_spec (args_size Tas + x) (args_size Tas)); [lia|]; f_equal; lia.
Qed.

Lemma close_arg i T Wsi x : nth_error Tas i = Some T -> nth_error Wss i = Some Wsi ->
  ρ (place_arg D Tas i x) = pack Wsi 0 x.
Proof.
  intros Hi HW; pose proof (Hgl _ _ _ Hi HW) as Hg.
  unfold place_arg; rewrite (nth_error_nth Tas i (TVar 0) Hi); cbv zeta.
  destruct (Nat.ltb_spec x (grp_len T)).
  - assert (Hl : i < length Tas) by (apply nth_error_Some; congruence).
    pose proof (args_size_skipn i Tas Hl) as Hs; rewrite (nth_error_nth Tas i (TVar 0) Hi) in Hs.
    unfold close_out; destruct (Nat.ltb_spec (args_size (skipn (S i) Tas) + x) (args_size Tas)); [|lia].
    eapply awit_arg; eauto.
  - unfold close_out, out_size.
    destruct (Nat.ltb_spec (args_size Tas + length D + (x - grp_len T)) (args_size Tas)); [lia|].
    unfold pack; unfold rng, entry, bnd in *.
    destruct (Nat.ltb_spec (args_size Tas + length D + (x - grp_len T) - args_size Tas) (length Ws)); [lia|].
    destruct (Nat.ltb_spec x (length Wsi)); [lia|]; f_equal; lia.
Qed.

Lemma subst_close_rcv t : subst ρ (ren (place_rcv D Tas) t) = subst (pack Ws 0) t.
Proof. rewrite subst_ren; apply subst_ext; intros; apply close_rcv. Qed.

Lemma subst_close_arg i T Wsi t : nth_error Tas i = Some T -> nth_error Wss i = Some Wsi ->
  subst ρ (ren (place_arg D Tas i) t) = subst (pack Wsi 0) t.
Proof. intros Hi HW; rewrite subst_ren; apply subst_ext; intros; eapply close_arg; eauto. Qed.

Lemma bsubst_close_arg i T Wsi b : nth_error Tas i = Some T -> nth_error Wss i = Some Wsi ->
  bsubst ρ (bmap (ren (place_arg D Tas i)) b) = bsubst (pack Wsi 0) b.
Proof. intros Hi HW; destruct b; simpl; [erewrite subst_close_arg|]; eauto. Qed.

(** A closed argument body: ∃Δᵢ.Rᵢ with Δᵢ instantiated by its witnesses. *)
Lemma close_arg_body i Di Ci Tsi Wsi :
  nth_error Tas i = Some (TEx Di Ci Tsi) -> nth_error Wss i = Some Wsi ->
  nth_error (map (subst ρ) (arg_bodies D Tas)) i =
  Some (TEx [] Ci (map (subst (pack Wsi 0)) Tsi)).
Proof.
  intros Hi HW; rewrite nth_error_map, nth_error_arg_bodies, Hi; cbn [option_map body].
  erewrite subst_close_arg by eauto; rewrite subst_ex_nil; reflexivity.
Qed.

(** T-Invk's instantiation, closed: the method's group gets the closed
    type arguments, and the receiver's scope its witnesses. *)
Lemma close_minst_pt Tms x :
  subst (cons_n (map (subst ρ) Tms) TVar) (up (length Tms) (pack Ws 0) x) =
  subst ρ (minst D Tas Tms x).
Proof.
  unfold minst; destruct (Nat.lt_ge_cases x (length Tms)) as [Hlt|Hge].
  - rewrite up_lt, cons_n_lt by auto; cbn [subst].
    rewrite cons_n_lt by (rewrite length_map; auto).
    rewrite (nth_indep (map _ Tms) _ (subst ρ (TVar 0))) by (rewrite length_map; lia).
    apply map_nth.
  - rewrite up_ge, cons_n_ge by auto; cbn [subst]; rewrite close_rcv, subst_ren.
    rewrite (subst_ext _ _ TVar), subst_var; [reflexivity|].
    intros i; unfold shift; rewrite cons_n_ge by (rewrite length_map; lia).
    rewrite length_map; f_equal; lia.
Qed.

Lemma close_minst Tms t :
  subst ρ (subst (minst D Tas Tms) t) =
  subst (cons_n (map (subst ρ) Tms) TVar) (subst (up (length Tms) (pack Ws 0)) t).
Proof.
  rewrite !subst_subst; apply subst_ext; intros x; symmetry; apply close_minst_pt.
Qed.

Lemma bclose_minst Tms b :
  bsubst ρ (bsubst (minst D Tas Tms) b) =
  bsubst (cons_n (map (subst ρ) Tms) TVar) (bsubst (up (length Tms) (pack Ws 0)) b).
Proof. destruct b; simpl; [rewrite close_minst|]; reflexivity. Qed.

(** [close_out] is a substitution from T-Invk's output context to the
    empty one. *)
Lemma smorph_close :
  cwits D Ws ->
  (forall i T Wsi, nth_error Tas i = Some T -> nth_error Wss i = Some Wsi -> cwits (grp T) Wsi) ->
  smorph (out_ctx D Tas ++ []) [] ρ.
Proof.
  intros [_ Hb] Hbs x l u Hx.
  destruct (Nat.lt_ge_cases x (args_size Tas)) as [Hlt|Hge].
  - destruct (args_size_locate Tas x Hlt) as [i [T [j [Hi [Hj ->]]]]].
    assert (Hil : i < length Wss) by (rewrite HWss; apply nth_error_Some; congruence).
    destruct (nth_error Wss i) as [Wsi|] eqn:HW; [|apply nth_error_None in HW; lia].
    rewrite lookup_out_arg with (T := T) in Hx by auto.
    destruct (nth_error (grp T) j) as [[l0 u0]|] eqn:E; [|discriminate].
    injection Hx as <- <-.
    assert (Ex : args_size (skipn (S i) Tas) + j = place_arg D Tas i j).
    { unfold place_arg; rewrite (nth_error_nth Tas i (TVar 0) Hi); cbv zeta.
      destruct (Nat.ltb_spec j (grp_len T)); [reflexivity|lia]. }
    pose proof (Hgl _ _ _ Hi HW) as Hg.
    destruct (nth_error Wsi j) as [W|] eqn:EW;
      [|apply nth_error_None in EW; unfold grp_len in *; lia].
    rewrite Ex, (close_arg i T Wsi j Hi HW), (pack_nth _ _ _ _ EW).
    cbn [fst snd emap]; rewrite !(bsubst_close_arg i T Wsi) by auto.
    exact (proj2 (Hbs _ _ _ Hi HW) _ _ _ _ E EW).
  - replace x with (args_size Tas + (x - args_size Tas)) in Hx |- * by lia.
    rewrite lookup_out_ge in Hx.
    set (z := x - args_size Tas) in *.
    destruct (Nat.lt_ge_cases z (length D)) as [Hz|Hz].
    + rewrite lookup_here in Hx by auto.
      destruct (nth_error D z) as [[l0 u0]|] eqn:E; [|discriminate].
      injection Hx as <- <-.
      destruct (nth_error Ws z) as [W|] eqn:EW;
        [|apply nth_error_None in EW; unfold rng, entry, bnd in *; lia].
      rewrite <- place_rcv_shift with (D := D), close_rcv, (pack_nth _ _ _ _ EW).
      cbn [fst snd emap]; rewrite !bsubst_bmap_ren.
      rewrite !(bsubst_ext (fun i => ρ (shift (args_size Tas) i)) (pack Ws 0))
        by (intros i; unfold shift; rewrite <- place_rcv_shift with (D := D); apply close_rcv).
      exact (Hb _ _ _ _ E EW).
    + rewrite lookup_ge in Hx by auto; discriminate.
Qed.

Section Match.

Hypothesis Hsc : super_closed.

(** ≺: in the empty context survives a substitution, for class types. *)
Lemma sdr_subst_ex σ C Ts R :
  sdr [] (TEx [] C Ts) R -> sdr [] (subst σ (TEx [] C Ts)) (subst σ R).
Proof.
  intros H; apply sdr_ex_inv in H as [C' [Xs [-> Hsd]]].
  rewrite !subst_ex_nil; apply SDR_N.
  exact (sd_subst Hsc _ _ _ Hsd _ _ (smorph_nil σ)).
Qed.

(** The static match, closed.  Every argument has an existential type, as
    in the empty context ([typing_nil_var]). *)
Lemma close_matches Ps Tms Us :
  length Ps = length Tms ->
  (forall i T, nth_error Tas i = Some T -> exists Di Ci Tsi, T = TEx Di Ci Tsi) ->
  matches Ps Tms (ren (shift (out_size D Tas))) (minst D Tas Tms)
          (sift (length Tms) (combine (arg_bodies D Tas) Us)) ->
  matches Ps (map (subst ρ) Tms) (fun P => subst ρ (ren (shift (out_size D Tas)) P))
          (cons_n (map (subst ρ) Tms) TVar)
          (sift (length Tms) (combine (map (subst ρ) (arg_bodies D Tas))
                                      (map (subst (up (length Tms) (pack Ws 0))) Us))).
Proof.
  intros HlP HT [H1 [H2 H3]]; split; [|split].
  - intros j Hj; destruct (H1 j Hj) as [R [U [Hin Hocc]]].
    apply In_sift in Hin as [i [HR [HU Hk]]].
    exists (subst ρ R), (subst (up (length Tms) (pack Ws 0)) U); split.
    + apply In_sift; exists i; rewrite !nth_error_map, HR, HU; cbn [option_map].
      rewrite keep_subst; auto.
    + assert (Hjn : j < length Tms) by (rewrite <- HlP; apply nth_error_Some; congruence).
      destruct U as [k|Du C Xs].
      * exfalso; cbn [grp_len grp length body occurs] in Hocc; apply Nat.eqb_eq in Hocc.
        rewrite keep_var_lt in Hk by lia; discriminate.
      * rewrite body_subst_ex, grp_len_subst_ex.
        change (grp_len (TEx Du C Xs)) with (length Du) in *.
        rewrite (proj2 (var_occurs_subst _ _ _ (fixes_up _ _ _ (fixes_up_lt _ _ _ Hjn)))).
        exact Hocc.
  - intros i P T HP HT'; apply nth_error_map_inv in HT' as [T0 [HT0 ->]].
    rewrite (H2 _ _ _ HP HT0); reflexivity.
  - intros R' U' Hin; apply In_sift in Hin as [i [HR [HU Hk]]].
    apply nth_error_map_inv in HR as [R [HR ->]]; apply nth_error_map_inv in HU as [U [HU ->]].
    rewrite keep_subst in Hk.
    destruct (H3 R U) as [Ts' [Hl Hsd]]; [apply In_sift; eauto|].
    rewrite nth_error_arg_bodies in HR.
    destruct (nth_error Tas i) as [T|] eqn:HTi; [|discriminate].
    destruct (HT _ _ HTi) as [Di [Ci [Tsi ->]]]; injection HR as <-.
    cbn [body] in Hsd.
    destruct U as [k|Du C Xs].
    + exfalso; cbn [grp_len grp length body subst] in Hsd, Hl.
      destruct Ts'; [|discriminate]; rewrite cons_n_ge in Hsd by (cbn; lia).
      destruct (Nat.lt_ge_cases k (length Tms)); [rewrite keep_var_lt in Hk by auto; discriminate|].
      unfold minst in Hsd; rewrite cons_n_ge in Hsd by (cbn; lia).
      apply sdr_ex_inv in Hsd as [? [? [E _]]]; discriminate.
    + change (grp_len (TEx Du C Xs)) with (length Du) in Hl.
      exists (map (subst ρ) Ts'); split; [rewrite grp_len_subst_ex, length_map; exact Hl|].
      rewrite body_subst_ex.
      assert (E : forall b,
        subst (cons_n (map (subst ρ) Ts') (cons_n (map (subst ρ) Tms) TVar))
              (subst (up (length Du) (up (length Tms) (pack Ws 0))) b) =
        subst ρ (subst (cons_n Ts' (minst D Tas Tms)) b)).
      { intros b; rewrite !subst_subst; apply subst_ext; intros x.
        unfold rng, entry, bnd in *; rewrite <- Hl.
        apply cons_n_up; intros y; apply close_minst_pt. }
      rewrite E; exact (sdr_subst_ex ρ _ _ _ Hsd).
Qed.

End Match.

End Close.
