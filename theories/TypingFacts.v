(** * Renaming preserves typing: weakening (TameFJ Lemma 11) *)

From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Variance Subtyping SubtypingFacts Lookup
  Wellform WellformFacts Typing.

(** Field types and method signatures mention only their class's (and
    method's) type parameters.  The lemmas below assume it; it follows from
    a well-formed class table. *)
Definition fields_closed : Prop :=
  forall C cd f S, CT C = Some cd -> In (f, S) (cfields cd) ->
    closed_at (length (cparams cd)) S.

Definition methods_closed : Prop :=
  forall C cd m md, CT C = Some cd -> In (m, md) (cmethods cd) ->
    let n := length (mtparams md) + length (cparams cd) in
    Forall (fun e => closed_b n (fst e) /\ closed_b n (snd e)) (mtparams md) /\
    Forall (closed_at n) (margs md) /\ closed_at n (mret md).

Lemma find_In {A} x (l : list (nat * A)) a : find x l = Some a -> In (x, a) l.
Proof.
  induction l as [|[y b] l IH]; simpl; [discriminate|].
  destruct (Nat.eqb_spec x y); [intros H; injection H as ->; subst; auto | auto].
Qed.

(** ** List lemmas *)

Lemma map_ext_Forall' {A B} (Q : A -> Prop) (f g : A -> B) l :
  Forall Q l -> (forall a, Q a -> f a = g a) -> map f l = map g l.
Proof. induction 1; intros H'; simpl; f_equal; auto. Qed.

Lemma existsb_ext_Forall {A} (Q : A -> Prop) (f g : A -> bool) l :
  Forall Q l -> (forall a, Q a -> f a = g a) -> existsb f l = existsb g l.
Proof. induction 1; intros H'; simpl; f_equal; auto. Qed.

Lemma existsb_map' {A B} (f : B -> bool) (g : A -> B) l :
  existsb f (map g l) = existsb (fun a => f (g a)) l.
Proof. induction l; simpl; f_equal; auto. Qed.

Lemma forallb_ext_in {A} (f g : A -> bool) l :
  (forall a, In a l -> f a = g a) -> forallb f l = forallb g l.
Proof. induction l; simpl; intros H; auto; rewrite H by auto; f_equal; auto. Qed.

Lemma combine_map' {A B C D} (f : A -> C) (g : B -> D) l1 l2 :
  combine (map f l1) (map g l2) = map (fun p => (f (fst p), g (snd p))) (combine l1 l2).
Proof. revert l2; induction l1; destruct l2; simpl; f_equal; auto. Qed.

(** ** Variance and occurrence under renaming *)

Definition inj_at (ρ : nat -> nat) (y : nat) : Prop := forall i, ρ i = ρ y -> i = y.

Lemma inj_at_up n ρ y : inj_at ρ y -> inj_at (upren n ρ) (n + y).
Proof.
  intros H i Hi; rewrite (upren_ge n ρ (n + y)) in Hi by lia.
  replace (n + y - n) with y in Hi by lia.
  destruct (lt_dec i n); [rewrite upren_lt in Hi by auto; lia|].
  rewrite upren_ge in Hi by lia.
  assert (ρ (i - n) = ρ y) as E by lia; apply H in E; lia.
Qed.

Lemma inj_at_lt n ρ j : j < n -> inj_at (upren n ρ) j.
Proof.
  intros Hj i Hi; rewrite (upren_lt n ρ j Hj) in Hi.
  destruct (lt_dec i n); [rewrite upren_lt in Hi by auto; lia|].
  rewrite upren_ge in Hi by lia; lia.
Qed.

Lemma var_occurs_ren t : forall ρ y, inj_at ρ y ->
  var_t (ρ y) (ren ρ t) = var_t y t /\ occurs (ρ y) (ren ρ t) = occurs y t.
Proof.
  induction t as [x|D C Ts HD HTs] using typ_ind'; intros ρ y Hy.
  - assert (E : (ρ y =? ρ x) = (y =? x)).
    { destruct (Nat.eqb_spec y x) as [->|Hne]; [apply Nat.eqb_refl|].
      apply Nat.eqb_neq; intros E; apply Hne; symmetry; apply Hy; auto. }
    cbn [ren var_t occurs]; rewrite E; auto.
  - rewrite ren_TEx; cbn [var_t occurs]; unfold rng, entry in *; rewrite length_map.
    replace (ρ y + length D) with (upren (length D) ρ (length D + y))
      by (rewrite upren_ge by lia; replace (length D + y - length D) with y by lia; lia).
    rewrite !(Nat.add_comm y).
    pose proof (inj_at_up (length D) ρ y Hy) as Hy'.
    set (ρ' := upren (length D) ρ) in *; set (y' := length D + y) in *.
    split; f_equal.
    + f_equal; rewrite map_map; eapply map_ext_Forall'; [exact HD|].
      intros [l u] [Hl Hu]; unfold evar, emap, vb; cbn [fst snd].
      destruct l as [l|], u as [u|]; cbn [bmap option_map bnd_prop fst snd] in *;
        try reflexivity; f_equal; f_equal;
        first [apply (proj1 (Hl _ _ Hy')) | apply (proj1 (Hu _ _ Hy'))].
    + f_equal; rewrite map_map; eapply map_ext_Forall'; [exact HTs|].
      intros t Ht; apply (proj1 (Ht _ _ Hy')).
    + rewrite existsb_map'; eapply existsb_ext_Forall; [exact HD|].
      intros [l u] [Hl Hu]; unfold entry_occurs, emap, bnd_occurs; cbn [fst snd].
      destruct l as [l|], u as [u|]; cbn [bmap option_map bnd_prop fst snd] in *;
        try reflexivity; f_equal;
        first [apply (proj2 (Hl _ _ Hy')) | apply (proj2 (Hu _ _ Hy'))].
    + rewrite existsb_map'; eapply existsb_ext_Forall; [exact HTs|].
      intros t Ht; apply (proj2 (Ht _ _ Hy')).
Qed.

Lemma existsb_ext' {A} (f g : A -> bool) l :
  (forall x, f x = g x) -> existsb f l = existsb g l.
Proof. intros H; induction l as [|x l IH]; simpl; [reflexivity|]; rewrite H, IH; reflexivity. Qed.

Lemma existsb_combine_map {A B} (f : A * B -> bool) (g : B -> B) vs Ts :
  existsb f (combine vs (map g Ts)) = existsb (fun p => f (fst p, g (snd p))) (combine vs Ts).
Proof.
  revert Ts; induction vs as [|v vs IH]; intros [|T Ts]; simpl; auto; rewrite IH; reflexivity.
Qed.

Lemma is_var_ren ρ y t : inj_at ρ y -> is_var (ρ y) (ren ρ t) = is_var y t.
Proof.
  intros Hy; destruct t as [x|D C Ts]; [|reflexivity]; cbn [ren is_var].
  destruct (Nat.eqb_spec x y) as [->|Hne]; [apply Nat.eqb_refl|].
  apply Nat.eqb_neq; intros H; apply Hne, Hy, H.
Qed.

Lemma pinned_ren ρ y U : inj_at ρ y -> pinned (ρ y) (ren ρ U) = pinned y U.
Proof.
  intros Hy; destruct U as [x|D C Ts]; [reflexivity|].
  rewrite ren_TEx; cbn [pinned]; rewrite existsb_combine_map.
  apply existsb_ext'; intros [v T]; cbn [fst snd]; f_equal.
  assert (Heq : upren (length D) ρ (length D + y) = length D + ρ y)
    by (rewrite upren_ge by lia; f_equal; f_equal; lia).
  rewrite length_map; unfold rng, entry, bnd in *; rewrite <- Heq.
  apply is_var_ren, inj_at_up, Hy.
Qed.

Lemma keep_ren n ζ U : keep n (ren (upren n ζ) U) = keep n U.
Proof.
  unfold keep; apply forallb_ext_in; intros j Hj; apply in_seq in Hj.
  pose proof (var_occurs_ren U (upren n ζ) j (inj_at_lt n ζ j ltac:(lia))) as [_ H2].
  pose proof (pinned_ren (upren n ζ) j U (inj_at_lt n ζ j ltac:(lia))) as H3.
  rewrite upren_lt in H2, H3 by lia; rewrite H2, H3; reflexivity.
Qed.

Lemma sift_ren n ζ (f : typ -> typ) RUs :
  sift n (map (fun p => (f (fst p), ren (upren n ζ) (snd p))) RUs) =
  map (fun p => (f (fst p), ren (upren n ζ) (snd p))) (sift n RUs).
Proof.
  unfold sift; induction RUs as [|[R U] RUs IH]; simpl; auto.
  rewrite keep_ren; destruct (keep n U); simpl; rewrite IH; reflexivity.
Qed.

(** ** Renaming commutes with instantiating a group *)

Lemma ren_cons_n ρ Ts σ σ' ξ' :
  (forall i, ren ρ (σ i) = σ' (ξ' i)) ->
  forall i, ren ρ (cons_n Ts σ i) = cons_n (map (ren ρ) Ts) σ' (upren (length Ts) ξ' i).
Proof.
  intros H i; unfold cons_n; rewrite length_map; destruct (lt_dec i (length Ts)).
  - rewrite upren_lt by auto; destruct (Nat.ltb_spec i (length Ts)); [|lia].
    rewrite (nth_indep (map _ Ts) _ (ren ρ (TVar 0))) by (rewrite length_map; lia).
    rewrite map_nth; reflexivity.
  - rewrite upren_ge by lia; destruct (Nat.ltb_spec i (length Ts)); [lia|].
    destruct (Nat.ltb_spec (length Ts + ξ' (i - length Ts)) (length Ts)); [lia|].
    rewrite H; f_equal; lia.
Qed.

(** ** Lookup commutes with renaming *)

Definition sig_ren (ξ : nat -> nat) (s : msig) : msig :=
  let '(Dm, Us, U) := s in
  (map (emap (ren (upren (length Dm) ξ))) Dm, map (ren (upren (length Dm) ξ)) Us,
   ren (upren (length Dm) ξ) U).

Lemma ren_up_inst_closed k n Ts t ζ :
  length Ts = n -> closed_at (k + n) t ->
  ren (upren k ζ) (subst (up k (inst Ts)) t) = subst (up k (inst (map (ren ζ) Ts))) t.
Proof.
  intros Hlen Hc; rewrite ren_subst; apply Hc; intros i Hi.
  unfold up; destruct (Nat.ltb_spec i k).
  - simpl; unfold upren; destruct (Nat.ltb_spec i k); [auto|lia].
  - rewrite !ren_ren; unfold inst.
    rewrite (nth_indep (map (ren ζ) Ts) _ (ren ζ (TVar (i - k))))
      by (rewrite length_map; lia).
    rewrite map_nth, ren_ren; apply ren_ext; intros j.
    unfold upren, shift; destruct (Nat.ltb_spec (k + j) k); [lia|].
    f_equal; f_equal; lia.
Qed.

Lemma closed_b_bmap k n Ts ζ b :
  length Ts = n -> closed_b (k + n) b ->
  bmap (ren (upren k ζ)) (bsubst (up k (inst Ts)) b) =
  bsubst (up k (inst (map (ren ζ) Ts))) b.
Proof. destruct b; simpl; intros; f_equal; apply ren_up_inst_closed with (n := n); auto. Qed.

Section Facts.

Hypothesis Hsc : super_closed.
Hypothesis Hpc : params_closed.
Hypothesis Hfc : fields_closed.
Hypothesis Hmc : methods_closed.

Lemma nren_nsubst_inst ζ cd C Ts :
  CT C = Some cd -> length Ts = length (cparams cd) ->
  nren ζ (nsubst (inst Ts) (csuper cd)) = nsubst (inst (map (ren ζ) Ts)) (csuper cd).
Proof.
  intros HC Hlen; destruct (csuper cd) as [E Vs] eqn:Hs; unfold nren, nsubst; simpl; f_equal.
  rewrite map_map; apply map_ext_in; intros t Hin.
  apply ren_inst_closed with (n := length (cparams cd)); auto.
  eapply closed_super; eauto; rewrite Hs; exact Hin.
Qed.

Lemma ftype_ren f N T : ftype f N T -> forall ζ, ftype f (nren ζ N) (ren ζ T).
Proof.
  induction 1 as [f C Ts cd S HC Hf Hlen | f C Ts cd T HC Hf Hlen _ IH]; intros ζ.
  - unfold nren; simpl.
    rewrite ren_inst_closed with (n := length (cparams cd)); auto.
    + apply FT_Class with cd; auto; rewrite length_map; auto.
    + apply (Hfc C cd f S HC (find_In _ _ _ Hf)).
  - unfold nren; simpl; eapply FT_Super; eauto; [rewrite length_map; auto|].
    rewrite <- nren_nsubst_inst with (cd := cd) (C := C); eauto.
Qed.

Lemma mtype_ren m N s : mtype m N s -> forall ζ, mtype m (nren ζ N) (sig_ren ζ s).
Proof.
  induction 1 as [m C Ts cd md HC Hm Hlen | m C Ts cd s HC Hm Hlen _ IH]; intros ζ.
  - destruct (Hmc _ _ _ _ HC (find_In _ _ _ Hm)) as [HD [HUs HU]].
    destruct md as [Dm U Us e]; unfold sig_of; cbn [mtparams margs mret] in *.
    unfold nren; cbn [fst snd].
    replace (sig_ren ζ (sig_subst (inst Ts) (Dm, Us, U)))
      with (sig_subst (inst (map (ren ζ) Ts)) (Dm, Us, U)).
    + apply (MT_Class _ _ _ cd {| mtparams := Dm; mret := U; margs := Us; mexp := e |});
        auto; rewrite length_map; auto.
    + simpl; rewrite length_map; f_equal; [f_equal|].
      * rewrite map_map; apply map_ext_in; intros [l u] Hin.
        apply (proj1 (Forall_forall _ _)) with (x := (l, u)) in HD as [Hl Hu]; auto.
        unfold esubst, emap; simpl; f_equal; symmetry;
          apply closed_b_bmap with (n := length (cparams cd)); auto.
      * rewrite map_map; apply map_ext_in; intros t Hin.
        symmetry; apply ren_up_inst_closed with (n := length (cparams cd)); auto.
        eapply Forall_forall; eauto.
      * symmetry; apply ren_up_inst_closed with (n := length (cparams cd)); auto.
  - unfold nren; simpl; eapply MT_Super; eauto; [rewrite length_map; auto|].
    rewrite <- nren_nsubst_inst with (cd := cd) (C := C); eauto.
Qed.

End Facts.

(** ** Renaming doesn't change the shape of T-Invk's output *)

Ltac arith' := unfold grp_len in *; arith.

Lemma grp_ren ξ T : grp (ren ξ T) = map (emap (ren (upren (grp_len T) ξ))) (grp T).
Proof. destruct T; reflexivity. Qed.

Lemma grp_len_ren ξ T : grp_len (ren ξ T) = grp_len T.
Proof. unfold grp_len; rewrite grp_ren, length_map; reflexivity. Qed.

Lemma args_size_ren ξ Tas : args_size (map (ren ξ) Tas) = args_size Tas.
Proof. induction Tas; simpl; rewrite ?grp_len_ren; lia. Qed.

Lemma out_size_ren f ξ D Tas : out_size (map (emap f) D) (map (ren ξ) Tas) = out_size D Tas.
Proof. unfold out_size; rewrite args_size_ren, length_map; reflexivity. Qed.

Lemma place_rcv_ren f ξ D Tas x :
  place_rcv (map (emap f) D) (map (ren ξ) Tas) x = place_rcv D Tas x.
Proof. unfold place_rcv; rewrite out_size_ren, args_size_ren, length_map; reflexivity. Qed.

Lemma nth_grp_len ξ Tas i : grp_len (nth i (map (ren ξ) Tas) (TVar 0)) = grp_len (nth i Tas (TVar 0)).
Proof.
  destruct (lt_dec i (length Tas)).
  - rewrite (nth_indep _ _ (ren ξ (TVar 0))) by (rewrite length_map; lia).
    rewrite map_nth; apply grp_len_ren.
  - rewrite !nth_overflow by (rewrite ?length_map; lia); reflexivity.
Qed.

Lemma place_arg_ren f ξ D Tas i x :
  place_arg (map (emap f) D) (map (ren ξ) Tas) i x = place_arg D Tas i x.
Proof.
  unfold place_arg; rewrite nth_grp_len, out_size_ren, skipn_map, args_size_ren; reflexivity.
Qed.

Lemma size_place_groups base Tas : size (place_groups base Tas) = args_size Tas.
Proof.
  revert base; induction Tas as [|T Tas IH]; intros base; simpl; auto.
  rewrite size_app, IH; simpl; rewrite length_map; unfold grp_len; lia.
Qed.

Lemma size_out D Tas : size (out_ctx D Tas) = out_size D Tas.
Proof. unfold out_ctx, out_size; rewrite size_app, size_place_groups; simpl; lia. Qed.

Lemma gren_place_groups ξ base Tas :
  gren (upren base ξ) (place_groups base Tas) = place_groups base (map (ren ξ) Tas).
Proof.
  revert base; induction Tas as [|T Tas IH]; intros base; simpl; auto.
  rewrite gren_app, grp_len_ren; simpl; f_equal.
  - rewrite <- IH; apply gren_ext; intros i; rewrite length_map, Nat.add_0_r.
    rewrite <- upren_add, Nat.add_comm; reflexivity.
  - f_equal; rewrite grp_ren, !map_map, length_map, Nat.add_0_r.
    apply map_ext; intros e; rewrite !emap_emap; apply emap_ext; intros t.
    rewrite !ren_ren; apply ren_ext; intros j; unfold upren, shift; ltb_split; arith'.
Qed.

Lemma gren_out ξ D Tas :
  gren ξ (out_ctx D Tas) = out_ctx (map (emap (ren (upren (length D) ξ))) D) (map (ren ξ) Tas).
Proof.
  unfold out_ctx; rewrite gren_app; simpl; rewrite !Nat.add_0_r, length_map.
  rewrite gren_place_groups; reflexivity.
Qed.

(** ** Renaming commutes with placing *)

Lemma ren_place n o k ρ ξ t :
  (forall x, x < n -> ρ x = o + x) -> (forall x, n <= x -> ρ x = k + (x - n)) ->
  o + n <= k ->
  ren (upren k ξ) (ren ρ t) = ren ρ (ren (upren n ξ) t).
Proof.
  intros H1 H2 Hk; rewrite !ren_ren; apply ren_ext; intros x.
  unfold upren at 2; destruct (Nat.ltb_spec x n).
  - rewrite H1 by auto; unfold upren; destruct (Nat.ltb_spec (o + x) k); [auto|lia].
  - rewrite H2 by auto; rewrite H2 by lia.
    unfold upren; destruct (Nat.ltb_spec (k + (x - n)) k); [lia|]; arith'.
Qed.

Lemma args_size_skipn i Tas :
  i < length Tas -> args_size (skipn (S i) Tas) + grp_len (nth i Tas (TVar 0)) <= args_size Tas.
Proof.
  revert i; induction Tas as [|T Tas IH]; intros i Hi; simpl in *; [lia|].
  destruct i as [|i]; simpl; [lia|].
  specialize (IH i ltac:(lia)); simpl in IH; lia.
Qed.

Lemma ren_place_arg D Tas i T ξ t :
  nth_error Tas i = Some T ->
  ren (upren (out_size D Tas) ξ) (ren (place_arg D Tas i) t) =
  ren (place_arg D Tas i) (ren (upren (grp_len T) ξ) t).
Proof.
  intros HT.
  assert (Hi : i < length Tas) by (apply nth_error_Some; congruence).
  assert (Hn : nth i Tas (TVar 0) = T) by (apply nth_error_nth; auto).
  apply ren_place with (o := args_size (skipn (S i) Tas)).
  - intros x Hx; unfold place_arg; rewrite Hn; destruct (Nat.ltb_spec x (grp_len T)); lia.
  - intros x Hx; unfold place_arg; rewrite Hn; destruct (Nat.ltb_spec x (grp_len T)); lia.
  - pose proof (args_size_skipn i Tas Hi); rewrite Hn in *; unfold out_size; lia.
Qed.

Lemma body_ren ξ T : body (ren ξ T) = ren (upren (grp_len T) ξ) (body T).
Proof.
  destruct T as [x|D C Ts].
  - simpl; rewrite upren_0; reflexivity.
  - rewrite ren_TEx; cbn [body grp_len grp]; rewrite ren_TEx; cbn [map length].
    f_equal; apply map_ext; intros t.
    apply ren_ext; intros; rewrite upren_0; reflexivity.
Qed.

Lemma ren_shift_up k ξ t : ren (upren k ξ) (ren (shift k) t) = ren (shift k) (ren ξ t).
Proof. rewrite !ren_ren; apply ren_ext; intros j; unfold upren, shift; ltb_split; arith'. Qed.

Lemma arg_bodies_ren fD ξ D Tas :
  arg_bodies (map (emap fD) D) (map (ren ξ) Tas) =
  map (ren (upren (out_size D Tas) ξ)) (arg_bodies D Tas).
Proof.
  unfold arg_bodies; rewrite length_map, map_map; apply map_ext_in; intros i Hi.
  apply in_seq in Hi.
  rewrite (nth_indep (map (ren ξ) Tas) _ (ren ξ (TVar 0))) by (rewrite length_map; lia).
  rewrite map_nth, body_ren.
  rewrite (ren_ext _ (place_arg _ _ i) (place_arg D Tas i)) by (intros; apply place_arg_ren).
  symmetry; apply ren_place_arg; apply nth_error_nth'; lia.
Qed.

Lemma ren_minst fD D Tas Tms ξ i :
  ren (upren (out_size D Tas) ξ) (minst D Tas Tms i) =
  minst (map (emap fD) D) (map (ren ξ) Tas) (map (ren (upren (out_size D Tas) ξ)) Tms)
        (upren (length Tms) (upren (length D) ξ) i).
Proof.
  unfold minst; apply ren_cons_n; intros x; cbv beta; cbn [ren].
  rewrite place_rcv_ren; f_equal; unfold place_rcv, out_size, upren; ltb_split; arith'.
Qed.

Lemma ren_subst_minst fD D Tas Tms ξ t :
  ren (upren (out_size D Tas) ξ) (subst (minst D Tas Tms) t) =
  subst (minst (map (emap fD) D) (map (ren ξ) Tas) (map (ren (upren (out_size D Tas) ξ)) Tms))
        (ren (upren (length Tms) (upren (length D) ξ)) t).
Proof. rewrite ren_subst, subst_ren; apply subst_ext; intros; apply ren_minst. Qed.

Lemma bren_subst_minst fD D Tas Tms ξ b :
  bmap (ren (upren (out_size D Tas) ξ)) (bsubst (minst D Tas Tms) b) =
  bsubst (minst (map (emap fD) D) (map (ren ξ) Tas) (map (ren (upren (out_size D Tas) ξ)) Tms))
         (bmap (ren (upren (length Tms) (upren (length D) ξ))) b).
Proof. destruct b; simpl; f_equal; apply ren_subst_minst. Qed.

Section Ren.

Hypothesis Hsc : super_closed.
Hypothesis Hpc : params_closed.
Hypothesis Hfc : fields_closed.
Hypothesis Hmc : methods_closed.

Lemma matches_ren Ps Tms lift θ RUs ρ ξ lift' θ' n ζ :
  matches Ps Tms lift θ RUs ->
  length Ps = n ->
  (forall P, ren ρ (lift P) = lift' (ren ξ P)) ->
  (forall i, ren ρ (θ i) = θ' (upren n ζ i)) ->
  matches (map (pmap (ren ξ)) Ps) (map (ren ρ) Tms) lift' θ'
          (map (fun p => (ren ρ (fst p), ren (upren n ζ) (snd p))) RUs).
Proof.
  intros [Hinf [Hexp Hpairs]] Hn Hl Hθ; split; [|split].
  - intros j Hj; rewrite nth_error_map in Hj.
    destruct (nth_error Ps j) as [[|P]|] eqn:E; cbn in Hj; try discriminate.
    assert (j < n) by (subst n; apply nth_error_Some; congruence).
    destruct (Hinf j E) as [R [U [Hin Hocc]]].
    exists (ren ρ R), (ren (upren n ζ) U); split.
    + apply in_map_iff; exists (R, U); auto.
    + rewrite body_ren, grp_len_ren.
      pose proof (var_occurs_ren (body U) (upren (grp_len U) (upren n ζ)) (grp_len U + j)
                    (inj_at_up _ _ _ (inj_at_lt n ζ j ltac:(lia)))) as [_ Ho].
      rewrite upren_ge, upren_lt in Ho by lia.
      replace (grp_len U + j - grp_len U) with j in Ho by lia; rewrite Ho; exact Hocc.
  - intros i P T HP HT.
    apply nth_error_map_inv in HP as [[|P0] [HP0 Heq]]; cbn in Heq; [discriminate|].
    injection Heq as ->.
    apply nth_error_map_inv in HT as [T0 [HT0 ->]].
    rewrite (Hexp _ _ _ HP0 HT0); apply Hl.
  - intros R' U' Hin; apply in_map_iff in Hin as [[R U] [Heq Hin]]; injection Heq as <- <-.
    destruct (Hpairs R U Hin) as [Ts' [Hlen Hsdr]].
    exists (map (ren ρ) Ts'); split; [rewrite length_map, grp_len_ren; auto|].
    pose proof (sdr_ren Hsc _ _ _ Hsdr _ _ (rmorph_nil ρ)) as H; cbn [snd fst].
    replace (subst (cons_n (map (ren ρ) Ts') θ') (body (ren (upren n ζ) U)))
      with (ren ρ (subst (cons_n Ts' θ) (body U))); [exact H|].
    rewrite body_ren, subst_ren, ren_subst; apply subst_ext; intros i.
    rewrite (ren_cons_n ρ Ts' θ θ' (upren n ζ) Hθ), Hlen; reflexivity.
Qed.

(** TameFJ Lemma 11: renaming preserves typing, for a renaming [ξ] that
    respects bounds ([rmorph]).  The type lives inside the output context
    [Ds], so it is renamed under [size Ds] variables, and the output groups
    themselves are renamed by [gren].  Weakening is the case
    [ξ = shift n].  By induction on the typing derivation. *)
Lemma typing_ren G Γ e T Ds :
  typing G Γ e T Ds -> forall G' ξ, rmorph G G' ξ ->
  typing G' (map (ren ξ) Γ) (eren ξ e) (ren (upren (size Ds) ξ) T) (gren ξ Ds).
Proof.
  induction 1 as [G Γ n T Hn
                 | G Γ C Ts fs Us es Hok Hf HUs Hes Hft Hty IHty
                 | G Γ e f D C Ts T He IHe Hf
                 | G Γ e U T Ds He IHe Hs Hctx HokT
                 | G Γ e D C Ts m Dm Us U Ps es Tas Tms He IHe Hm HPs HlenP HlenTms HTas HUs
                     Hes IHes Hmatch Hargs Hb];
    intros G' ξ Hr.
  - (* T_Var *)
    cbn [size gren eren]; rewrite (ren_ext T (upren 0 ξ) ξ) by (intros; apply upren_0).
    apply T_Var; rewrite nth_error_map, Hn; reflexivity.
  - (* T_New *)
    cbn [size gren eren]; rewrite (ren_ext _ (upren 0 ξ) ξ) by (intros; apply upren_0).
    assert (E : ren ξ (TEx [] C Ts) = TEx [] C (map (ren ξ) Ts))
      by (rewrite ren_TEx; cbn [map length]; f_equal; apply map_ext; intros;
          apply ren_ext; intros; apply upren_0).
    pose proof (ok_t_ren Hsc Hpc _ _ _ _ Hok Hr) as Hok'; rewrite E in Hok' |- *.
    apply T_New with fs (map (ren ξ) Us); auto; try (rewrite length_map; auto).
    + intros i f U Hfi HU; apply nth_error_map_inv in HU as [U0 [HU ->]].
      exact (ftype_ren Hsc Hfc _ _ _ (Hft _ _ _ Hfi HU) ξ).
    + intros i e U Hei HU.
      apply nth_error_map_inv in Hei as [e0 [He0 ->]].
      apply nth_error_map_inv in HU as [U0 [HU0 ->]].
      specialize (IHty _ _ _ He0 HU0 G' ξ Hr); cbn [size gren] in IHty.
      rewrite (ren_ext _ (upren 0 ξ) ξ) in IHty by (intros; apply upren_0); exact IHty.
  - (* T_Field *)
    cbn [size gren eren]; rewrite Nat.add_0_r.
    specialize (IHe G' ξ Hr); cbn [size gren] in IHe.
    rewrite (ren_ext _ (upren 0 ξ) ξ), ren_TEx in IHe by (intros; apply upren_0).
    eapply T_Field; [exact IHe|].
    exact (ftype_ren Hsc Hfc _ _ _ Hf (upren (length D) ξ)).
  - (* T_Subs *)
    specialize (IHe G' ξ Hr); cbn [size gren].
    eapply T_Subs; [exact IHe| | eapply ok_ctx_ren; eauto
                   | rewrite (ren_ext _ (upren 0 ξ) ξ) by (intros; apply upren_0);
                     eapply ok_t_ren; eauto].
    pose proof (st_ren Hsc _ _ _ Hs _ _ (rmorph_groups Ds G G' ξ Hr))
      as H; cbn [bmap option_map] in H.
    rewrite size_gren.
    replace (ren (shift (size Ds)) (ren (upren 0 ξ) T))
      with (ren (upren (size Ds) ξ) (ren (shift (size Ds)) T)); [exact H|].
    rewrite !ren_ren; apply ren_ext; intros; unfold upren, shift; ltb_split; arith.
  - (* T_Invk *)
    set (ζ := upren (length D) ξ).
    specialize (IHe G' ξ Hr); cbn [size gren] in IHe.
    rewrite (ren_ext _ (upren 0 ξ) ξ), ren_TEx in IHe by (intros; apply upren_0).
    pose proof (mtype_ren Hsc Hmc _ _ _ Hm ζ) as Hm1; cbn [sig_ren nren fst snd] in Hm1.
    pose proof (rmorph_groups (out_ctx D Tas) G G' ξ Hr) as Hr'.
    rewrite gren_out in Hr' |- *; rewrite size_out in Hr' |- *.
    rewrite ren_subst_minst with (fD := ren ζ), HlenTms.
    cbn [eren]; apply T_Invk with (C := C) (Ts := map (ren ζ) Ts)
      (Dm := map (emap (ren (upren (length Dm) ζ))) Dm)
      (Us := map (ren (upren (length Dm) ζ)) Us).
    + exact IHe.
    + exact Hm1.
    + intros i P HP; apply nth_error_map_inv in HP as [P0 [HP0 ->]].
      eapply ok_p_ren; eauto.
    + rewrite !length_map; auto.
    + rewrite !length_map; auto.
    + rewrite !length_map; auto.
    + rewrite !length_map; auto.
    + intros i ei Ti Hei HTi.
      apply nth_error_map_inv in Hei as [e0 [He0 ->]].
      apply nth_error_map_inv in HTi as [T0 [HT0 ->]].
      specialize (IHes _ _ _ He0 HT0 G' ξ Hr); cbn [size gren] in IHes.
      rewrite (ren_ext _ (upren 0 ξ) ξ) in IHes by (intros; apply upren_0); exact IHes.
    + rewrite out_size_ren, (arg_bodies_ren (ren ζ)), length_map, combine_map'.
      rewrite (sift_ren (length Dm) ζ (ren (upren (out_size D Tas) ξ))).
      eapply matches_ren; [exact Hmatch | exact HlenP | |].
      * intros P; apply ren_shift_up.
      * intros i; rewrite ren_minst with (fD := ren ζ), HlenTms; reflexivity.
    + intros i R Ui HR HUi.
      rewrite (arg_bodies_ren (ren ζ)) in HR.
      apply nth_error_map_inv in HR as [R0 [HR0 ->]].
      apply nth_error_map_inv in HUi as [U0 [HU0 ->]].
      pose proof (st_ren Hsc _ _ _ (Hargs _ _ _ HR0 HU0) _ _ Hr') as H.
      cbn [bmap option_map] in H.
      rewrite ren_subst_minst with (fD := ren ζ), HlenTms in H; exact H.
    + intros i l u T Hi HT.
      apply nth_error_map_inv in Hi as [[l0 u0] [Hi Heq]]; injection Heq as -> ->.
      apply nth_error_map_inv in HT as [T0 [HT0 ->]].
      destruct (Hb _ _ _ _ Hi HT0) as [Hl Hu].
      pose proof (st_ren Hsc _ _ _ Hl _ _ Hr') as Hlo.
      pose proof (st_ren Hsc _ _ _ Hu _ _ Hr') as Hup.
      rewrite bren_subst_minst with (fD := ren ζ), HlenTms in Hlo, Hup.
      cbn [bmap option_map] in Hlo, Hup; split; assumption.
Qed.

End Ren.
