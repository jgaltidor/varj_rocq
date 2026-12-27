(** * Substitution preserves typing (TameFJ Lemma 21, restated)

    TameFJ's Lemma 21 says that substituting types for variables gives a
    derivation with the substituted type and output context.  That is false
    (gap 5 in [docs/references.md]): an argument of a method call may have
    type ∃∅.X, and substituting ∃Δ'.N for X gives the argument a group Δ'
    that T-Invk then opens, so the output context grows.

    The restated lemma, [typing_subst] at the end of this file, lets the
    output context change.  Typing [e] with [σ] applied gives some type
    [T'] and output [Ds'], and a substitution [τ] from the old output's
    scope [Ds ++ G] to the new one's [Ds' ++ G'] that agrees with [σ] on
    [G], keeps variables within their bounds, and makes [T'] a subtype of
    [τ T].  Derivations with an empty output context end in T-Var, T-New or
    T-Subs, which substitution preserves exactly: for them [T'] is [σ T]
    itself.  That is the case subject reduction uses, since method bodies
    are typed with an empty output context. *)

From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Variance Subtyping SubtypingFacts Lookup
  Wellform WellformFacts UBound WellformSubst Typing TypingFacts ClassTableFacts.

(** ** Renaming and substitution *)

Lemma ren_id t : ren (fun i => i) t = t.
Proof. rewrite ren_as_subst; apply subst_var. Qed.

Lemma ren_shift0 t : ren (shift 0) t = t.
Proof. rewrite <- (ren_id t) at 2; apply ren_ext; intros; reflexivity. Qed.

Lemma emap_shift0 e : emap (ren (shift 0)) e = e.
Proof. destruct e as [[l|] [u|]]; unfold emap; cbn; rewrite ?ren_shift0; reflexivity. Qed.

Lemma up_0 σ i : up 0 σ i = σ i.
Proof.
  unfold up; destruct (Nat.ltb_spec i 0); [lia|]; rewrite Nat.sub_0_r; apply ren_shift0.
Qed.

Lemma up_ge n σ i : n <= i -> up n σ i = ren (shift n) (σ (i - n)).
Proof. intros; unfold up; destruct (Nat.ltb_spec i n); [lia|reflexivity]. Qed.

Lemma bsubst_bmap_ren σ ξ b : bsubst σ (bmap (ren ξ) b) = bsubst (fun i => σ (ξ i)) b.
Proof. destruct b; simpl; f_equal; apply subst_ren. Qed.

Lemma bmap_ren_bsubst σ ξ b : bmap (ren ξ) (bsubst σ b) = bsubst (fun i => ren ξ (σ i)) b.
Proof. destruct b; simpl; f_equal; apply ren_subst. Qed.

(** Substituting under a group of [n] variables commutes with moving the
    group's outer variables past [s] (or [s']) others, when the
    substitution [τH] on the moved variables is [σ] moved past [s']. *)
Lemma place_subst_comm n s s' τH σ t :
  (forall y, τH (s + y) = ren (shift s') (σ y)) ->
  subst (up n τH) (ren (upren n (shift s)) t) = ren (upren n (shift s')) (subst (up n σ) t).
Proof.
  intros H; rewrite subst_ren, ren_subst; apply subst_ext; intros x.
  destruct (lt_dec x n).
  - rewrite upren_lt, !up_lt by auto; cbn [ren]; rewrite upren_lt by auto; reflexivity.
  - rewrite upren_ge by lia; rewrite (up_ge n τH) by (unfold shift; lia).
    replace (n + shift s (x - n) - n) with (s + (x - n)) by (unfold shift; lia).
    rewrite H, (up_ge n σ x) by lia.
    rewrite !ren_ren; apply ren_ext; intros j; cbv beta; unfold upren, shift; ltb_split; lia.
Qed.

(** ** Occurrence and variance under substitution

    With o ⊗ * = * (deviation 8 in [docs/rules.md]), a variable that
    doesn't occur in a type has variance * there.  So substituting types
    that don't mention a variable for the other variables changes neither
    whether it occurs nor whether it is pinned, and sift keeps the same
    pairs. *)

Lemma transform_Bi v : transform v Bi = Bi.
Proof. destruct v; reflexivity. Qed.

Lemma meets_Bi l : Forall (fun v => v = Bi) l -> meets l = Bi.
Proof. induction 1 as [|v l Hv _ IH]; simpl; [reflexivity|]; rewrite Hv, IH; reflexivity. Qed.

Lemma zipvar_Bi vs ws : Forall (fun v => v = Bi) ws -> zipvar vs ws = Bi.
Proof.
  revert ws; induction vs as [|v vs IH]; intros ws H; [reflexivity|].
  destruct H as [|w ws Hw Hws]; [reflexivity|]; simpl; rewrite Hw, transform_Bi, (IH ws Hws).
  reflexivity.
Qed.

Lemma existsb_false_Forall {A} (f : A -> bool) l :
  Forall (fun a => f a = false) l -> existsb f l = false.
Proof. induction 1; simpl; auto; rewrite H; auto. Qed.

Lemma Forall_existsb_false {A} (f : A -> bool) l :
  existsb f l = false -> Forall (fun a => f a = false) l.
Proof.
  induction l as [|a l IH]; simpl; intros H; constructor;
    apply orb_false_iff in H as [H1 H2]; auto.
Qed.

Lemma var_not_occurs t : forall y, occurs y t = false -> var_t y t = Bi.
Proof.
  induction t as [x|D C Ts HD HTs] using typ_ind'; intros y H.
  - cbn [occurs var_t] in *; rewrite H; reflexivity.
  - cbn [occurs var_t] in *; apply orb_false_iff in H as [H1 H2].
    apply Forall_existsb_false in H1, H2.
    rewrite meets_Bi, zipvar_Bi; [reflexivity| |].
    + apply Forall_map; eapply Forall_impl; [|exact (Forall_and HTs H2)].
      intros t [Ht Ho]; apply Ht, Ho.
    + apply Forall_map; eapply Forall_impl; [|exact (Forall_and HD H1)].
      intros [l u] [[Hl Hu] Ho]; unfold entry_occurs, evar in *; cbn [fst snd] in *.
      apply orb_false_iff in Ho as [Hl' Hu'].
      destruct l as [l|], u as [u|]; cbn [vb bnd_occurs bnd_prop] in *;
        try rewrite (Hl _ Hl'); try rewrite (Hu _ Hu'); reflexivity.
Qed.

Lemma occurs_ren_miss t : forall ξ y, (forall i, ξ i <> y) -> occurs y (ren ξ t) = false.
Proof.
  induction t as [x|D C Ts HD HTs] using typ_ind'; intros ξ y H.
  - cbn; apply Nat.eqb_neq; intros E; apply (H x); auto.
  - rewrite ren_TEx; cbn [occurs]; unfold rng, entry in *; rewrite length_map.
    assert (H' : forall i, upren (length D) ξ i <> y + length D).
    { intros i; unfold upren; destruct (Nat.ltb_spec i (length D)); [lia|].
      specialize (H (i - length D)); lia. }
    apply orb_false_iff; split; rewrite existsb_map'; apply existsb_false_Forall.
    + eapply Forall_impl; [|exact HD].
      intros [l u] [Hl Hu]; unfold entry_occurs, emap, bnd_occurs; cbn [fst snd] in *.
      destruct l as [l|], u as [u|]; cbn [bmap option_map bnd_prop] in *;
        repeat match goal with |- (_ || _) = false => apply orb_false_iff; split end;
        try reflexivity; first [apply Hl | apply Hu]; exact H'.
    + eapply Forall_impl; [|exact HTs]; intros t Ht; apply Ht, H'.
Qed.

Lemma occurs_ren_shift n y t : occurs (n + y) (ren (shift n) t) = occurs y t.
Proof.
  assert (Hi : inj_at (shift n) y) by (intros i Hi; unfold shift in Hi; lia).
  exact (proj2 (var_occurs_ren t (shift n) y Hi)).
Qed.

(** [fixes ρ y]: [ρ] keeps [y], and [y] occurs in no other variable's image. *)
Definition fixes (ρ : nat -> typ) (y : nat) : Prop :=
  ρ y = TVar y /\ forall k, k <> y -> occurs y (ρ k) = false.

Lemma fixes_up_lt n ρ y : y < n -> fixes (up n ρ) y.
Proof.
  intros Hy; split; [apply up_lt; auto|].
  intros k Hk; destruct (Nat.ltb_spec k n).
  - rewrite up_lt by auto; cbn; apply Nat.eqb_neq; auto.
  - rewrite up_ge by auto; apply occurs_ren_miss; intros i; unfold shift; lia.
Qed.

Lemma fixes_up g ρ y : fixes ρ y -> fixes (up g ρ) (g + y).
Proof.
  intros [H1 H2]; split.
  - rewrite up_ge by lia; replace (g + y - g) with y by lia; rewrite H1; reflexivity.
  - intros k Hk; destruct (Nat.ltb_spec k g).
    + rewrite up_lt by auto; cbn; apply Nat.eqb_neq; lia.
    + rewrite up_ge by auto; rewrite occurs_ren_shift; apply H2; lia.
Qed.

Lemma var_occurs_subst t : forall ρ y, fixes ρ y ->
  var_t y (subst ρ t) = var_t y t /\ occurs y (subst ρ t) = occurs y t.
Proof.
  induction t as [x|D C Ts HD HTs] using typ_ind'; intros ρ y [H1 H2].
  - cbn [subst var_t occurs]; destruct (Nat.eqb_spec y x) as [<-|Hne].
    + rewrite H1; cbn [var_t occurs]; rewrite Nat.eqb_refl; auto.
    + assert (E : occurs y (ρ x) = false) by (apply H2; auto).
      rewrite E, var_not_occurs by auto; auto.
  - rewrite subst_TEx; cbn [var_t occurs]; unfold rng, entry in *; rewrite length_map.
    pose proof (fixes_up (length D) ρ y (conj H1 H2)) as Hf.
    rewrite !(Nat.add_comm y).
    split; f_equal.
    + f_equal; rewrite map_map; eapply map_ext_Forall'; [exact HD|].
      intros [l u] [Hl Hu]; unfold evar, emap, vb; cbn [fst snd].
      destruct l as [l|], u as [u|]; cbn [bmap option_map bnd_prop fst snd] in *;
        try reflexivity; f_equal; f_equal;
        first [apply (proj1 (Hl _ _ Hf)) | apply (proj1 (Hu _ _ Hf))].
    + f_equal; rewrite map_map; eapply map_ext_Forall'; [exact HTs|].
      intros t Ht; apply (proj1 (Ht _ _ Hf)).
    + rewrite existsb_map'; eapply existsb_ext_Forall; [exact HD|].
      intros [l u] [Hl Hu]; unfold entry_occurs, emap, bnd_occurs; cbn [fst snd].
      destruct l as [l|], u as [u|]; cbn [bmap option_map bnd_prop fst snd] in *;
        try reflexivity; f_equal;
        first [apply (proj2 (Hl _ _ Hf)) | apply (proj2 (Hu _ _ Hf))].
    + rewrite existsb_map'; eapply existsb_ext_Forall; [exact HTs|].
      intros t Ht; apply (proj2 (Ht _ _ Hf)).
Qed.

Lemma is_var_occurs y t : is_var y t = true -> occurs y t = true.
Proof. destruct t; simpl; [rewrite Nat.eqb_sym; auto | discriminate]. Qed.

Lemma is_var_fixes ρ y t : fixes ρ y -> is_var y (subst ρ t) = is_var y t.
Proof.
  intros Hf; destruct t as [x|D C Ts]; [|reflexivity]; cbn [subst is_var].
  destruct (Nat.eqb_spec x y) as [->|Hne]; [rewrite (proj1 Hf); apply Nat.eqb_refl|].
  destruct (is_var y (ρ x)) eqn:E; [|reflexivity].
  apply is_var_occurs in E; rewrite (proj2 Hf x Hne) in E; discriminate.
Qed.

Lemma pinned_fixes ρ y D C Ts :
  fixes ρ y -> pinned y (subst ρ (TEx D C Ts)) = pinned y (TEx D C Ts).
Proof.
  intros Hf; rewrite subst_TEx; cbn [pinned]; rewrite existsb_combine_map.
  apply existsb_ext'; intros [v T]; cbn [fst snd]; f_equal.
  rewrite length_map; apply is_var_fixes, fixes_up, Hf.
Qed.

(** A substitution that fixes the method's variables keeps sift's choice. *)
Lemma keep_fixes n ρ U : (forall j, j < n -> fixes ρ j) -> keep n (subst ρ U) = keep n U.
Proof.
  intros H; unfold keep; apply forallb_ext_in; intros j Hj; apply in_seq in Hj.
  specialize (H j ltac:(lia)) as Hf; destruct U as [x|D C Ts].
  - cbn [subst]; destruct (Nat.eqb_spec x j) as [->|Hne]; [rewrite (proj1 Hf); reflexivity|].
    rewrite (proj2 Hf x Hne); cbn [occurs]; rewrite (proj2 (Nat.eqb_neq j x)) by auto.
    reflexivity.
  - rewrite (proj2 (var_occurs_subst _ ρ j Hf)), (pinned_fixes ρ j D C Ts Hf); reflexivity.
Qed.

Lemma keep_subst n ζ U : keep n (subst (up n ζ) U) = keep n U.
Proof. apply keep_fixes; intros j Hj; apply fixes_up_lt; exact Hj. Qed.

(** Sift drops an argument whose declared type is one of the method's own
    variables, since that variable occurs there but isn't pinned. *)
Lemma keep_var_lt n k : k < n -> keep n (TVar k) = false.
Proof.
  intros Hk; unfold keep; apply not_true_iff_false; intros H.
  rewrite forallb_forall in H; specialize (H k (proj2 (in_seq n 0 k) ltac:(lia))).
  cbn in H; rewrite Nat.eqb_refl in H; discriminate.
Qed.

(** ** Sift, by index *)

Lemma In_combine_nth {A B} (l1 : list A) (l2 : list B) a b :
  In (a, b) (combine l1 l2) <-> exists i, nth_error l1 i = Some a /\ nth_error l2 i = Some b.
Proof.
  revert l2; induction l1 as [|x l1 IH]; intros [|y l2]; simpl.
  - split; [tauto|intros [i [H _]]; destruct i; discriminate].
  - split; [tauto|intros [i [H _]]; destruct i; discriminate].
  - split; [tauto|intros [i [_ H]]; destruct i; discriminate].
  - split.
    + intros [E|Hin]; [injection E as -> ->; exists 0; auto|].
      apply IH in Hin as [i [H1 H2]]; exists (S i); auto.
    + intros [[|i] [H1 H2]]; simpl in *.
      * injection H1 as ->; injection H2 as ->; auto.
      * right; apply IH; eauto.
Qed.

Lemma In_sift n A B R U :
  In (R, U) (sift n (combine A B)) <->
  exists i, nth_error A i = Some R /\ nth_error B i = Some U /\ keep n U = true.
Proof.
  unfold sift; split; intros H.
  - apply filter_In in H as [H1 H2]; apply In_combine_nth in H1 as [i [? ?]]; eauto.
  - destruct H as [i [H1 [H2 H3]]]; apply filter_In; split; [apply In_combine_nth; eauto|exact H3].
Qed.

Lemma nth_error_arg_bodies D Tas i :
  nth_error (arg_bodies D Tas) i =
  option_map (fun T => ren (place_arg D Tas i) (body T)) (nth_error Tas i).
Proof.
  unfold arg_bodies; rewrite nth_error_map, nth_error_seq.
  destruct (Nat.ltb_spec i (length Tas)).
  - cbn; rewrite (nth_error_nth' Tas (TVar 0)) by auto; reflexivity.
  - cbn; rewrite (proj2 (nth_error_None Tas i)) by lia; reflexivity.
Qed.

(** ** Lookup in T-Invk's output context *)

Lemma lookup_nil_group H x : lookup ([] :: H) x = lookup H x.
Proof.
  simpl; rewrite Nat.sub_0_r; destruct (lookup H x); simpl; [rewrite emap_shift0|]; reflexivity.
Qed.

Lemma lookup_app Ds G y :
  lookup (Ds ++ G) (size Ds + y) = option_map (emap (ren (shift (size Ds)))) (lookup G y).
Proof.
  induction Ds as [|D Ds IH]; cbn [app size].
  - simpl; destruct (lookup G y); simpl; [rewrite emap_shift0|]; reflexivity.
  - rewrite <- Nat.add_assoc, lookup_there, IH.
    destruct (lookup G y); simpl; [|reflexivity].
    f_equal; rewrite emap_emap; apply emap_ext; intros t; rewrite ren_ren.
    apply ren_ext; intros i; unfold shift; lia.
Qed.

Lemma rmorph_app Ds H : rmorph H (Ds ++ H) (shift (size Ds)).
Proof. intros x e Hx; unfold shift; rewrite lookup_app, Hx; reflexivity. Qed.

Lemma place_rcv_shift D Tas x : place_rcv D Tas x = args_size Tas + x.
Proof. unfold place_rcv, out_size; destruct (Nat.ltb_spec x (length D)); lia. Qed.

Lemma lookup_place_groups Tas : forall base H i T j,
  nth_error Tas i = Some T -> j < grp_len T ->
  lookup (place_groups base Tas ++ H) (args_size (skipn (S i) Tas) + j) =
  option_map (emap (ren (fun x => if x <? grp_len T then args_size (skipn (S i) Tas) + x
                                  else args_size Tas + base + (x - grp_len T))))
             (nth_error (grp T) j).
Proof.
  induction Tas as [|T0 Tas IH]; intros base H i T j Hi Hj; [destruct i; discriminate|].
  cbn [place_groups]; rewrite <- app_assoc; cbn [app].
  destruct i as [|i]; simpl in Hi.
  - change (skipn 1 (T0 :: Tas)) with Tas; injection Hi as <-.
    rewrite <- (size_place_groups (base + grp_len T0) Tas).
    rewrite lookup_app, lookup_here by (rewrite length_map; exact Hj).
    rewrite nth_error_map; destruct (nth_error (grp T0) j); [|reflexivity]; cbn [option_map]; f_equal.
    rewrite emap_emap; apply emap_ext; intros t; rewrite ren_ren; apply ren_ext; intros x.
    cbv beta; rewrite !size_place_groups; unfold upren, shift.
    change (args_size (T0 :: Tas)) with (grp_len T0 + args_size Tas); ltb_split; lia.
  - change (skipn (S (S i)) (T0 :: Tas)) with (skipn (S i) Tas).
    rewrite IH with (T := T) by auto; change (args_size (T0 :: Tas)) with (grp_len T0 + args_size Tas).
    destruct (nth_error (grp T) j); [|reflexivity]; cbn [option_map]; f_equal.
    apply emap_ext; intros t; apply ren_ext; intros x; ltb_split; lia.
Qed.

Lemma lookup_out_arg D Tas G i T j :
  nth_error Tas i = Some T -> j < grp_len T ->
  lookup (out_ctx D Tas ++ G) (args_size (skipn (S i) Tas) + j) =
  option_map (emap (ren (place_arg D Tas i))) (nth_error (grp T) j).
Proof.
  intros Hi Hj; unfold out_ctx; rewrite <- app_assoc.
  rewrite lookup_place_groups with (T := T) by auto.
  destruct (nth_error (grp T) j); [|reflexivity]; cbn [option_map]; f_equal.
  apply emap_ext; intros t; apply ren_ext; intros x.
  unfold place_arg; rewrite (nth_error_nth Tas i (TVar 0) Hi); cbv zeta.
  unfold out_size; ltb_split; lia.
Qed.

Lemma lookup_out_ge D Tas G z :
  lookup (out_ctx D Tas ++ G) (args_size Tas + z) =
  option_map (emap (ren (shift (args_size Tas)))) (lookup (D :: G) z).
Proof.
  unfold out_ctx; rewrite <- app_assoc; cbn [app].
  rewrite <- (size_place_groups (length D) Tas); apply lookup_app.
Qed.

Lemma args_size_locate Tas x : x < args_size Tas ->
  exists i T j, nth_error Tas i = Some T /\ j < grp_len T /\ x = args_size (skipn (S i) Tas) + j.
Proof.
  induction Tas as [|T Tas IH]; cbn [args_size]; intros Hx; [lia|].
  destruct (Nat.ltb_spec x (args_size Tas)).
  - destruct (IH ltac:(lia)) as [i [T' [j [H1 [H2 H3]]]]]; exists (S i), T', j; simpl; auto.
  - exists 0, T, (x - args_size Tas); simpl; split; [auto|split; lia].
Qed.

(** ** The substitution τ on T-Invk's output scope

    The old output's scope is the argument groups, then the receiver's
    group, then [G].  [τ] sends an argument group's variable to the same
    variable of the argument's new group ([amap]), and a variable of the
    receiver's scope to [up n σ] of it, moved past the new argument
    groups. *)

Fixpoint amap (Tas Tas' : list typ) (x : nat) : nat :=
  match Tas, Tas' with
  | _ :: Tas1, _ :: Tas1' =>
      if x <? args_size Tas1 then amap Tas1 Tas1' x else args_size Tas1' + (x - args_size Tas1)
  | _, _ => x
  end.

Definition otau (n : nat) (Tas Tas' : list typ) (σ : nat -> typ) (x : nat) : typ :=
  if x <? args_size Tas then TVar (amap Tas Tas' x)
  else ren (shift (args_size Tas')) (up n σ (x - args_size Tas)).

Lemma amap_arg Tas : forall Tas' i T j, length Tas = length Tas' ->
  nth_error Tas i = Some T -> j < grp_len T ->
  amap Tas Tas' (args_size (skipn (S i) Tas) + j) = args_size (skipn (S i) Tas') + j.
Proof.
  induction Tas as [|T0 Tas IH]; intros [|T0' Tas'] i T j Hlen Hi Hj; try discriminate.
  - destruct i; discriminate.
  - injection Hlen as Hlen; cbn [amap]; destruct i as [|i]; simpl in Hi.
    + change (skipn 1 (T0 :: Tas)) with Tas; change (skipn 1 (T0' :: Tas')) with Tas'.
      injection Hi as ->; destruct (Nat.ltb_spec (args_size Tas + j) (args_size Tas)); [lia|].
      f_equal; lia.
    + change (skipn (S (S i)) (T0 :: Tas)) with (skipn (S i) Tas).
      change (skipn (S (S i)) (T0' :: Tas')) with (skipn (S i) Tas').
      assert (Hl : i < length Tas) by (apply nth_error_Some; congruence).
      pose proof (args_size_skipn i Tas Hl) as Hs.
      rewrite (nth_error_nth Tas i (TVar 0) Hi) in Hs.
      destruct (Nat.ltb_spec (args_size (skipn (S i) Tas) + j) (args_size Tas)); [|lia].
      apply IH with T; auto.
Qed.

Lemma otau_rcv n Tas Tas' σ x :
  otau n Tas Tas' σ (args_size Tas + x) = ren (shift (args_size Tas')) (up n σ x).
Proof.
  unfold otau; destruct (Nat.ltb_spec (args_size Tas + x) (args_size Tas)); [lia|].
  replace (args_size Tas + x - args_size Tas) with x by lia; reflexivity.
Qed.

Lemma otau_arg n Tas Tas' σ i T j :
  length Tas = length Tas' -> nth_error Tas i = Some T -> j < grp_len T ->
  otau n Tas Tas' σ (args_size (skipn (S i) Tas) + j) = TVar (args_size (skipn (S i) Tas') + j).
Proof.
  intros Hlen Hi Hj.
  assert (Hl : i < length Tas) by (apply nth_error_Some; congruence).
  pose proof (args_size_skipn i Tas Hl) as Hs.
  rewrite (nth_error_nth Tas i (TVar 0) Hi) in Hs.
  unfold otau; destruct (Nat.ltb_spec (args_size (skipn (S i) Tas) + j) (args_size Tas)); [|lia].
  f_equal; apply amap_arg with T; auto.
Qed.

Lemma otau_G n Tas Tas' σ y :
  otau n Tas Tas' σ (args_size Tas + n + y) = ren (shift (args_size Tas' + n)) (σ y).
Proof.
  rewrite <- Nat.add_assoc, otau_rcv, up_ge by lia.
  replace (n + y - n) with y by lia; rewrite ren_ren; apply ren_ext; intros; unfold shift; lia.
Qed.

Lemma nth_tvars a n x :
  x < n -> nth x (map (fun j => TVar (a + j)) (seq 0 n)) (TVar 0) = TVar (a + x).
Proof.
  intros Hx; apply nth_error_nth; rewrite nth_error_map, nth_error_seq.
  destruct (Nat.ltb_spec x n); [reflexivity|lia].
Qed.

Lemma body_subst_ex ρ Du C Xs :
  body (subst ρ (TEx Du C Xs)) = subst (up (length Du) ρ) (body (TEx Du C Xs)).
Proof.
  rewrite subst_TEx; cbn [body]; rewrite subst_TEx; cbn [map length]; f_equal.
  apply map_ext; intros; apply subst_ext; intros; rewrite up_0; reflexivity.
Qed.

Lemma grp_len_subst_ex ρ Du C Xs : grp_len (subst ρ (TEx Du C Xs)) = grp_len (TEx Du C Xs).
Proof. unfold grp_len; rewrite subst_TEx; cbn [grp]; apply length_map. Qed.

(** Instantiating a group after substituting under it is substituting
    after instantiating, when the two agree outside the group. *)
Lemma cons_n_up Ts θ θ' ρ τ :
  (forall x, subst θ' (ρ x) = subst τ (θ x)) ->
  forall x, subst (cons_n (map (subst τ) Ts) θ') (up (length Ts) ρ x) = subst τ (cons_n Ts θ x).
Proof.
  intros H x; unfold cons_n at 2; destruct (Nat.ltb_spec x (length Ts)).
  - rewrite up_lt by auto; cbn [subst]; unfold cons_n; rewrite length_map.
    destruct (Nat.ltb_spec x (length Ts)); [|lia].
    rewrite (nth_indep _ _ (subst τ (TVar 0))) by (rewrite length_map; lia).
    apply map_nth.
  - rewrite up_ge by auto; rewrite subst_ren, <- H; apply subst_ext; intros k; cbv beta.
    unfold cons_n, shift; rewrite length_map.
    destruct (Nat.ltb_spec (length Ts + k) (length Ts)); [lia|].
    f_equal; lia.
Qed.

Section Tau.

Variables (σ : nat -> typ) (D D' : rng) (Tas : list typ).
Hypothesis HD : length D' = length D.

Local Abbreviation Tas' := (map (subst σ) Tas).
Local Abbreviation τ := (otau (length D) Tas Tas' σ).

(** An argument whose group keeps its size: its placed types map to the
    placed substituted types. *)
Lemma subst_place_arg i T t :
  nth_error Tas i = Some T -> grp_len (subst σ T) = grp_len T ->
  subst τ (ren (place_arg D Tas i) t) = ren (place_arg D' Tas' i) (subst (up (grp_len T) σ) t).
Proof.
  intros Hi Hg.
  assert (Hn : nth i Tas (TVar 0) = T) by (apply nth_error_nth; auto).
  assert (Hn' : nth i Tas' (TVar 0) = subst σ T)
    by (apply nth_error_nth; rewrite nth_error_map, Hi; reflexivity).
  assert (Hlen : length Tas = length Tas') by (rewrite length_map; auto).
  rewrite subst_ren, ren_subst; apply subst_ext; intros x.
  unfold place_arg; cbv zeta; rewrite Hn, Hn', Hg.
  destruct (lt_dec x (grp_len T)).
  - rewrite up_lt by auto; cbn [ren]; ltb_split; try lia.
    apply otau_arg with T; auto.
  - rewrite up_ge by lia; rewrite ren_ren; ltb_split; try lia.
    unfold out_size; rewrite otau_G; apply ren_ext; intros k; cbv beta; unfold shift, out_size.
    ltb_split; unfold rng, entry, bnd in *; lia.
Qed.

Lemma bsubst_place_arg i T b :
  nth_error Tas i = Some T -> grp_len (subst σ T) = grp_len T ->
  bsubst τ (bmap (ren (place_arg D Tas i)) b) =
  bmap (ren (place_arg D' Tas' i)) (bsubst (up (grp_len T) σ) b).
Proof. intros; destruct b; simpl; f_equal; apply subst_place_arg; auto. Qed.

Lemma otau_place_rcv z :
  subst τ (TVar (place_rcv D Tas z)) = ren (place_rcv D' Tas') (up (length D) σ z).
Proof.
  cbn [subst]; rewrite place_rcv_shift, otau_rcv.
  apply ren_ext; intros; rewrite place_rcv_shift; reflexivity.
Qed.

(** τ through T-Invk's [T̄/Ȳ]: instantiating the substituted signature
    with [τ Tms] is τ after instantiating the old one. *)
Lemma minst_subst Tms x :
  subst (minst D' Tas' (map (subst τ) Tms)) (up (length Tms) (up (length D) σ) x) =
  subst τ (minst D Tas Tms x).
Proof.
  unfold minst; apply cons_n_up; intros z; cbv beta.
  rewrite otau_place_rcv, ren_as_subst; reflexivity.
Qed.

(** An argument's new body is a subtype of τ of its old body.  They are
    equal, except when the argument had a type variable [y] and [σ y] is an
    existential type ∃Δ.N: then the new body N, with Δ opened, packs back
    into τ of the old body, which is ∃Δ.N itself (SE-Pack). *)
Lemma arg_sub G' i T :
  nth_error Tas i = Some T ->
  st (out_ctx D' Tas' ++ G') (Some (ren (place_arg D' Tas' i) (body (subst σ T))))
     (Some (subst τ (ren (place_arg D Tas i) (body T)))).
Proof.
  intros Hi.
  assert (Hlen : length Tas = length Tas') by (rewrite length_map; auto).
  assert (Hi' : nth_error Tas' i = Some (subst σ T))
    by (rewrite nth_error_map, Hi; reflexivity).
  assert (Hn' : nth i Tas' (TVar 0) = subst σ T) by (apply nth_error_nth; auto).
  destruct T as [y|Di C Vs].
  - assert (E : subst τ (ren (place_arg D Tas i) (body (TVar y))) =
                ren (shift (out_size D' Tas')) (σ y)).
    { cbn [body ren subst]; unfold place_arg; rewrite (nth_error_nth Tas i (TVar 0) Hi); cbv zeta.
      unfold grp_len; cbn [grp length]; destruct (Nat.ltb_spec y 0); [lia|].
      unfold out_size; rewrite Nat.sub_0_r, otau_G, HD; reflexivity. }
    rewrite E; cbn [subst] in Hi', Hn' |- *.
    destruct (σ y) as [z|Δ C Ws] eqn:Hσ.
    + cbn [body ren]; unfold place_arg; rewrite Hn'; cbv zeta; unfold grp_len; cbn [grp length].
      destruct (Nat.ltb_spec z 0); [lia|]; rewrite Nat.sub_0_r; apply ST_SE, SE_Refl.
    + set (Ts := map (fun j => TVar (args_size (skipn (S i) Tas') + j)) (seq 0 (length Δ))).
      assert (Hpt : forall x, pack Ts 0 (upren (length Δ) (shift (out_size D' Tas')) x) =
                              TVar (place_arg D' Tas' i x)).
      { intros x; unfold pack, Ts, place_arg; rewrite Hn'; cbv zeta; rewrite length_map, length_seq.
        unfold grp_len; cbn [grp]; destruct (lt_dec x (length Δ)).
        - rewrite upren_lt by auto; ltb_split; unfold rng, entry, bnd in *; try lia.
          apply nth_tvars; auto.
        - rewrite upren_ge by lia; unfold shift; ltb_split; unfold rng, entry, bnd in *; try lia.
          f_equal; lia. }
      cbn [body]; rewrite !ren_TEx; cbn [map length].
      apply ST_SE; apply SE_Pack' with (Ts := Ts) (k := 0).
      * reflexivity.
      * rewrite map_map; apply map_ext; intros w; rewrite subst_ren, ren_as_subst.
        apply subst_ext; intros x; rewrite upren_0, Hpt; reflexivity.
      * unfold Ts; rewrite !length_map, length_seq; reflexivity.
      * intros j l u T Hj HT.
        apply nth_error_map_inv in Hj as [[l0 u0] [Hj E']]; unfold emap in E'; cbn in E'.
        injection E' as -> ->.
        unfold Ts in HT; apply nth_error_map_inv in HT as [k [Hk ->]].
        rewrite nth_error_seq in Hk; destruct (Nat.ltb_spec j (length Δ)) as [Hjl|]; [|discriminate].
        injection Hk as <-; cbv beta; rewrite ?Nat.add_0_l.
        rewrite bsubst_bmap_ren, (bsubst_ext _ (fun x => TVar (place_arg D' Tas' i x))) by exact Hpt.
        rewrite bsubst_ren; eapply ST_LBound; rewrite lookup_nil_group.
        rewrite lookup_out_arg with (T := TEx Δ C Ws) by first [exact Hi' | exact Hjl].
        cbn [grp]; rewrite Hj; reflexivity.
      * intros j l u T Hj HT.
        apply nth_error_map_inv in Hj as [[l0 u0] [Hj E']]; unfold emap in E'; cbn in E'.
        injection E' as -> ->.
        unfold Ts in HT; apply nth_error_map_inv in HT as [k [Hk ->]].
        rewrite nth_error_seq in Hk; destruct (Nat.ltb_spec j (length Δ)) as [Hjl|]; [|discriminate].
        injection Hk as <-; cbv beta; rewrite ?Nat.add_0_l.
        rewrite bsubst_bmap_ren, (bsubst_ext _ (fun x => TVar (place_arg D' Tas' i x))) by exact Hpt.
        rewrite bsubst_ren; eapply ST_UBound; rewrite lookup_nil_group.
        rewrite lookup_out_arg with (T := TEx Δ C Ws) by first [exact Hi' | exact Hjl].
        cbn [grp]; rewrite Hj; reflexivity.
  - rewrite body_subst_ex, subst_place_arg with (T := TEx Di C Vs);
      [apply ST_SE, SE_Refl | exact Hi | apply grp_len_subst_ex].
Qed.

End Tau.

(** ** Small facts *)

Lemma subst_up_inst_closed k n Ts t ζ :
  length Ts = n -> closed_at (k + n) t ->
  subst (up k ζ) (subst (up k (inst Ts)) t) = subst (up k (inst (map (subst ζ) Ts))) t.
Proof.
  intros Hlen Hc; rewrite subst_subst; apply Hc; intros i Hi.
  destruct (Nat.ltb_spec i k).
  - rewrite !up_lt by auto; cbn [subst]; apply up_lt; auto.
  - rewrite !up_ge by auto; rewrite subst_ren.
    rewrite (subst_ext _ _ (fun j => ren (shift k) (ζ j)))
      by (intros j; rewrite up_ge by (unfold shift; lia); unfold shift; f_equal; f_equal; lia).
    rewrite <- ren_subst; f_equal; unfold inst.
    rewrite (nth_indep (map (subst ζ) Ts) _ (subst ζ (TVar (i - k)))) by (rewrite length_map; lia).
    rewrite map_nth; reflexivity.
Qed.

Lemma closed_b_subst k n Ts ζ b :
  length Ts = n -> closed_b (k + n) b ->
  bmap (subst (up k ζ)) (bmap (subst (up k (inst Ts))) b) =
  bmap (subst (up k (inst (map (subst ζ) Ts)))) b.
Proof. destruct b; simpl; intros; f_equal; apply subst_up_inst_closed with (n := n); auto. Qed.

Lemma sd_refl G C Xs : length Xs = length (VT C) -> sd G (C, Xs) (C, Xs).
Proof.
  intros H; apply SD_Var; auto; intros i v T U Hv HT HU; rewrite HT in HU; injection HU as <-.
  destruct v; constructor; apply ST_SE, SE_Refl.
Qed.

Lemma sdr_var_inv G x R : sdr G (TVar x) R -> R = TVar x.
Proof. intros H; inversion H; auto. Qed.

Lemma sdr_ex_inv G C Ws R :
  sdr G (TEx [] C Ws) R -> exists C' Xs, R = TEx [] C' Xs /\ sd G (C, Ws) (C', Xs).
Proof. intros H; inversion H; subst; eauto. Qed.

Lemma smorph_nil τ : smorph [] [] τ.
Proof. intros x l u H; simpl in H; discriminate. Qed.

Lemma ok_ctx_app G A B : ok_ctx G (A ++ B) <-> ok_ctx G B /\ ok_ctx (B ++ G) A.
Proof.
  induction A as [|D A IH]; cbn [app ok_ctx]; [tauto|].
  rewrite <- app_assoc; tauto.
Qed.

Lemma ok_rng_nil G : ok_rng G [].
Proof. apply W_Rng; intros i l u H; destruct i; simpl in H; discriminate. Qed.

Lemma wfs_nil_l H H' τ : wfs H H' τ -> wfs ([] :: H) H' τ.
Proof.
  intros [Hm [Hok [Hub Hex]]]; split; [|split; [|split]]; auto.
  - intros x l u Hx; rewrite lookup_nil_group in Hx; apply Hm; auto.
  - intros x Hx; rewrite lookup_nil_group in Hx; auto.
Qed.

(** An argument typed with an empty output and a type variable [y]:
    [y] is a variable of the context. *)
Lemma typing_nil_var G Γ e y :
  typing G Γ e (TVar y) [] -> ok_env G Γ -> lookup G y <> None.
Proof.
  intros H HΓ; remember (TVar y) as T; remember (@nil rng) as Ds.
  destruct H; subst; try discriminate.
  - match goal with Hn : nth_error Γ _ = Some _ |- _ => apply HΓ in Hn; inversion Hn; auto end.
  - match goal with Ho : ok_t _ (TVar _) |- _ => inversion Ho; auto end.
  - unfold out_ctx in HeqDs; apply app_eq_nil in HeqDs as [_ E]; discriminate.
Qed.

Section Facts.

Hypothesis Hsc : super_closed.
Hypothesis Hpc : params_closed.
Hypothesis Hfc : fields_closed.
Hypothesis Hmc : methods_closed.
Hypothesis Hobj : CT Object = None.

(** ** Field and method lookup under substitution *)

Lemma nsubst_super ζ cd C Ts :
  CT C = Some cd -> length Ts = length (cparams cd) ->
  nsubst ζ (nsubst (inst Ts) (csuper cd)) = nsubst (inst (map (subst ζ) Ts)) (csuper cd).
Proof.
  intros HC Hlen; destruct (csuper cd) as [E Vs] eqn:Hs; unfold nsubst; simpl; f_equal.
  rewrite map_map; apply map_ext_in; intros t Hin.
  apply subst_inst_closed with (n := length (cparams cd)); auto.
  eapply (closed_super Hsc); eauto; rewrite Hs; exact Hin.
Qed.

Lemma ftype_subst f N T : ftype f N T -> forall ζ, ftype f (nsubst ζ N) (subst ζ T).
Proof.
  induction 1 as [f C Ts cd S HC Hf Hlen | f C Ts cd T HC Hf Hlen _ IH]; intros ζ.
  - unfold nsubst; simpl.
    rewrite subst_inst_closed with (n := length (cparams cd)); auto.
    + apply FT_Class with cd; auto; rewrite length_map; auto.
    + apply (Hfc C cd f S HC (find_In _ _ _ Hf)).
  - unfold nsubst; simpl; eapply FT_Super; eauto; [rewrite length_map; auto|].
    rewrite <- nsubst_super with (cd := cd) (C := C); eauto.
Qed.

Lemma mtype_subst m N s : mtype m N s -> forall ζ, mtype m (nsubst ζ N) (sig_subst ζ s).
Proof.
  induction 1 as [m C Ts cd md HC Hm Hlen | m C Ts cd s HC Hm Hlen _ IH]; intros ζ.
  - destruct (Hmc _ _ _ _ HC (find_In _ _ _ Hm)) as [HD [HUs HU]].
    destruct md as [Dm U Us e]; unfold sig_of; cbn [mtparams margs mret] in *.
    unfold nsubst; cbn [fst snd].
    replace (sig_subst ζ (sig_subst (inst Ts) (Dm, Us, U)))
      with (sig_subst (inst (map (subst ζ) Ts)) (Dm, Us, U)).
    + apply (MT_Class _ _ _ cd {| mtparams := Dm; mret := U; margs := Us; mexp := e |});
        auto; rewrite length_map; auto.
    + simpl; rewrite length_map; f_equal; [f_equal|].
      * rewrite map_map; apply map_ext_in; intros [l u] Hin.
        apply (proj1 (Forall_forall _ _)) with (x := (l, u)) in HD as [Hl Hu]; auto.
        unfold esubst, emap; simpl; f_equal; symmetry;
          apply closed_b_subst with (n := length (cparams cd)); auto.
      * rewrite map_map; apply map_ext_in; intros t Hin.
        symmetry; apply subst_up_inst_closed with (n := length (cparams cd)); auto.
        eapply Forall_forall; eauto.
      * symmetry; apply subst_up_inst_closed with (n := length (cparams cd)); auto.
  - unfold nsubst; simpl; eapply MT_Super; eauto; [rewrite length_map; auto|].
    rewrite <- nsubst_super with (cd := cd) (C := C); eauto.
Qed.

(** A well-formed class type has the class's arity. *)
Lemma ok_ex_arity G Δ C Ws : ok_t G (TEx Δ C Ws) -> length Ws = length (VT C).
Proof.
  intros H; inversion H as [|G0 D0 C0 Ts0 _ HN]; subst.
  inversion HN as [G1|G1 C1 Ts1 cd HC Hlen _ _]; subst; unfold VT.
  - rewrite Hobj; reflexivity.
  - rewrite HC, length_map; auto.
Qed.

(** ** Well-formed substitutions under new groups *)

Lemma wfs_weaken H H' τ P :
  wfs H H' τ -> ok_rng H' P -> wfs H (P :: H') (fun x => ren (shift (length P)) (τ x)).
Proof.
  intros [Hm [Hok [Hub Hex]]] HP; split; [|split; [|split]].
  - intros x l u Hx; destruct (Hm _ _ _ Hx) as [Hlo Hup].
    apply (st_weaken Hsc P) in Hlo, Hup; rewrite bmap_ren_bsubst in Hlo, Hup.
    cbn [bmap option_map] in Hlo, Hup; split; assumption.
  - intros x Hx; eapply (ok_t_ren Hsc Hpc); [apply Hok; auto|apply rmorph_shift].
  - apply (ubok_cons_facts Hsc); auto; apply ok_rng_facts; auto.
  - apply ubex_cons; auto; apply ok_rng_facts; auto.
Qed.

(** The argument groups of T-Invk's output stay well formed: an old group
    becomes its substituted copy, and an argument of type [y] with [σ y] an
    existential type ∃Δ.N gains the group Δ, which is well formed because
    [σ y] is. *)
Lemma ok_pg_subst G G' σ : forall Tas Hs Hs' τH,
  wfs (Hs ++ G) (Hs' ++ G') τH ->
  (forall y, τH (size Hs + y) = ren (shift (size Hs')) (σ y)) ->
  (forall i y, nth_error Tas i = Some (TVar y) -> ok_t G' (σ y)) ->
  ok_ctx (Hs ++ G) (place_groups (size Hs) Tas) ->
  ok_ctx (Hs' ++ G') (place_groups (size Hs') (map (subst σ) Tas)).
Proof.
  induction Tas as [|T Tas IH]; intros Hs Hs' τH Hw Hτ Hv Hok; [exact I|].
  cbn [place_groups map] in Hok |- *.
  apply ok_ctx_app in Hok as [[_ HP] Hrest]; cbn [app] in HP, Hrest.
  apply ok_ctx_app; cbn [app].
  assert (Hv' : forall i y, nth_error Tas i = Some (TVar y) -> ok_t G' (σ y))
    by (intros i y Hi; apply (Hv (S i) y Hi)).
  destruct T as [y|Di C Vs].
  - cbn [grp_len grp map length subst] in HP, Hrest |- *; rewrite Nat.add_0_r in Hrest.
    destruct (σ y) as [z|Δ C Ws] eqn:Hσ.
    + cbn [grp_len grp map length]; rewrite Nat.add_0_r.
      split; [split; [exact I|apply ok_rng_nil]|].
      apply (IH ([] :: Hs) ([] :: Hs') (up 0 τH)); auto.
      * apply (wfs_up Hsc Hpc [] _ _ τH Hw), ok_rng_facts, ok_rng_nil.
      * intros y'; cbn [size length]; rewrite up_0; apply Hτ.
    + assert (HΔ : ok_rng G' Δ)
        by (specialize (Hv 0 y eq_refl); rewrite Hσ in Hv; inversion Hv; auto).
      pose proof (ok_rng_ren Hsc Hpc _ _ HΔ _ _ (rmorph_app Hs' G')) as HP'.
      set (P' := map (emap (ren (upren (length Δ) (shift (size Hs'))))) Δ) in *.
      change (grp_len (TEx Δ C Ws)) with (length Δ); change (grp (TEx Δ C Ws)) with Δ; fold P'.
      split; [split; [exact I|exact HP']|].
      replace (size Hs' + length Δ) with (size (P' :: Hs'))
        by (unfold P'; cbn [size]; rewrite length_map; unfold rng, entry, bnd in *; lia).
      apply (IH ([] :: Hs) (P' :: Hs') (fun x => ren (shift (length P')) (τH x))); auto.
      * apply wfs_nil_l, wfs_weaken; auto.
      * intros y'; cbn [size length]; rewrite Hτ, ren_ren; apply ren_ext; intros; unfold shift; lia.
  - change (grp_len (TEx Di C Vs)) with (length Di) in HP, Hrest.
    change (grp (TEx Di C Vs)) with Di in HP, Hrest.
    set (P := map (emap (ren (upren (length Di) (shift (size Hs))))) Di) in *.
    set (P' := map (emap (ren (upren (length Di) (shift (size Hs')))))
                   (map (esubst (up (length Di) σ)) Di)).
    assert (EP : map (esubst (up (length P) τH)) P = P').
    { unfold P, P'; rewrite length_map, !map_map; apply map_ext; intros e.
      unfold esubst; rewrite !emap_emap; apply emap_ext; intros t.
      apply place_subst_comm; exact Hτ. }
    pose proof (ok_rng_subst Hsc Hpc _ _ HP _ _ Hw) as HP1.
    pose proof (wfs_up Hsc Hpc P _ _ τH Hw (ok_rng_facts _ _ HP1)) as Hw1.
    rewrite EP in HP1, Hw1.
    rewrite subst_TEx; unfold grp_len; cbn [grp]; rewrite length_map.
    change (map (emap (subst (up (length Di) σ))) Di) with (map (esubst (up (length Di) σ)) Di).
    fold P'.
    split; [split; [exact I|exact HP1]|].
    match goal with |- context [size Hs' + ?n] =>
      replace (size Hs' + n) with (size (P' :: Hs'))
        by (unfold P'; cbn [size]; rewrite !length_map; unfold rng, entry, bnd in *; lia)
    end.
    replace (size Hs + length Di) with (size (P :: Hs)) in Hrest
      by (unfold P; cbn [size]; rewrite !length_map; unfold rng, entry, bnd in *; lia).
    apply (IH (P :: Hs) (P' :: Hs') (up (length P) τH)); auto.
    intros y; cbn [size]; unfold P, P'; rewrite !length_map.
    rewrite up_ge by lia.
    match goal with |- context [τH ?a] =>
      replace a with (size Hs + y) by (unfold rng, entry, bnd in *; lia) end.
    rewrite Hτ, ren_ren; apply ren_ext; intros; unfold shift, rng, entry, bnd in *; lia.
Qed.

(** ** τ keeps T-Invk's output variables within their bounds *)

Lemma smorph_otau G G' σ D Tas :
  smorph G G' σ ->
  smorph (out_ctx D Tas ++ G) (out_ctx (map (esubst (up (length D) σ)) D) (map (subst σ) Tas) ++ G')
         (otau (length D) Tas (map (subst σ) Tas) σ).
Proof.
  intros Hm x l u Hx.
  assert (HD : length (map (esubst (up (length D) σ)) D) = length D) by apply length_map.
  assert (Hlen : length Tas = length (map (subst σ) Tas)) by (rewrite length_map; auto).
  destruct (lt_dec x (args_size Tas)) as [Hlt|Hge].
  - destruct (args_size_locate Tas x Hlt) as [i [T [j [Hi [Hj ->]]]]].
    rewrite lookup_out_arg with (T := T) in Hx by auto.
    destruct T as [y|Di C Vs]; [unfold grp_len in Hj; cbn in Hj; lia|].
    cbn [grp] in Hx.
    match type of Hx with context [@nth_error ?A ?L j] =>
      destruct (@nth_error A L j) as [[l0 u0]|] eqn:Hl0; [|cbn [option_map] in Hx; congruence] end.
    cbn [option_map] in Hx; unfold emap in Hx; cbn [fst snd] in Hx; injection Hx as <- <-.
    assert (Hi' : nth_error (map (subst σ) Tas) i = Some (subst σ (TEx Di C Vs)))
      by (rewrite nth_error_map, Hi; reflexivity).
    pose proof (grp_len_subst_ex σ Di C Vs) as Hg.
    rewrite otau_arg with (T := TEx Di C Vs) by auto.
    rewrite !(bsubst_place_arg σ D _ Tas HD i (TEx Di C Vs)) by auto.
    assert (Hlk : lookup (out_ctx (map (esubst (up (length D) σ)) D) (map (subst σ) Tas) ++ G')
                    (args_size (skipn (S i) (map (subst σ) Tas)) + j) =
                  Some (bmap (ren (place_arg (map (esubst (up (length D) σ)) D) (map (subst σ) Tas) i))
                          (bsubst (up (grp_len (TEx Di C Vs)) σ) l0),
                        bmap (ren (place_arg (map (esubst (up (length D) σ)) D) (map (subst σ) Tas) i))
                          (bsubst (up (grp_len (TEx Di C Vs)) σ) u0))).
    { rewrite lookup_out_arg with (T := subst σ (TEx Di C Vs)) by (auto; rewrite Hg; auto).
      rewrite subst_TEx; cbn [grp]; rewrite nth_error_map.
      unfold rng, entry, bnd in *; rewrite Hl0; reflexivity. }
    split; [eapply ST_LBound | eapply ST_UBound]; exact Hlk.
  - replace x with (args_size Tas + (x - args_size Tas)) in Hx |- * by lia.
    rewrite lookup_out_ge in Hx.
    destruct (lookup (D :: G) (x - args_size Tas)) as [[l0 u0]|] eqn:Hz;
      [|cbn [option_map] in Hx; congruence].
    cbn [option_map] in Hx; unfold emap in Hx; cbn [fst snd] in Hx; injection Hx as <- <-.
    destruct (smorph_up Hsc D G G' σ Hm _ _ _ Hz) as [Hlo Hup].
    assert (Hb : forall b, bsubst (otau (length D) Tas (map (subst σ) Tas) σ)
                             (bmap (ren (shift (args_size Tas))) b) =
                           bmap (ren (shift (args_size (map (subst σ) Tas))))
                             (bsubst (up (length D) σ) b)).
    { intros b; rewrite bsubst_bmap_ren, bmap_ren_bsubst; apply bsubst_ext; intros w; apply otau_rcv. }
    rewrite !Hb, otau_rcv.
    assert (Eo : forall D' Tas', out_ctx D' Tas' ++ G' = place_groups (length D') Tas' ++ D' :: G')
      by (intros; unfold out_ctx; rewrite <- app_assoc; reflexivity).
    rewrite Eo.
    pose proof (rmorph_app (place_groups (length (map (esubst (up (length D) σ)) D)) (map (subst σ) Tas))
                           (map (esubst (up (length D) σ)) D :: G')) as Hr.
    rewrite size_place_groups in Hr.
    split; [exact (st_ren Hsc _ _ _ Hlo _ _ Hr)
           |exact (st_ren Hsc _ _ _ Hup _ _ Hr)].
Qed.

(** ** The T-Invk case *)

Section Invk.

Variables (σ : nat -> typ) (D : rng) (Tas : list typ).

Local Abbreviation ζ := (up (length D) σ).
Local Abbreviation D' := (map (esubst (up (length D) σ)) D).
Local Abbreviation Tas' := (map (subst σ) Tas).
Local Abbreviation τ := (otau (length D) Tas (map (subst σ) Tas) σ).

Lemma lenD' : length D' = length D.
Proof. apply length_map. Qed.

Lemma ok_out_subst G G' :
  wfs G G' σ ->
  (forall i y, nth_error Tas i = Some (TVar y) -> ok_t G' (σ y)) ->
  ok_ctx G (out_ctx D Tas) -> ok_ctx G' (out_ctx D' Tas').
Proof.
  intros Hw Hv Hok; unfold out_ctx in *.
  apply ok_ctx_app in Hok as [[_ HD] Hpg]; cbn [app] in HD, Hpg.
  pose proof (ok_rng_subst Hsc Hpc _ _ HD _ _ Hw) as HD'.
  pose proof (wfs_up Hsc Hpc D G G' σ Hw (ok_rng_facts _ _ HD')) as Hw'.
  apply ok_ctx_app; split; [split; [exact I|exact HD']|]; cbn [app].
  replace (length D') with (size [D']) by (cbn [size]; lia).
  apply (ok_pg_subst G G' σ Tas [D] [D'] ζ); auto.
  - intros y; cbn [size]; rewrite lenD', !Nat.add_0_r, up_ge by lia.
    replace (length D + y - length D) with y by lia; reflexivity.
  - cbn [size]; rewrite Nat.add_0_r; exact Hpg.
Qed.

(** T-Invk's Match premise survives substitution: with [σ] applied to the
    explicit type arguments [Ps] and [τ] to the inferred ones [Tms], the
    substituted call's sifted pairs still match. *)
Lemma matches_subst G' Ps Tms (Dm : rng) Us :
  length Ps = length Dm -> length Tms = length Dm -> length Tas = length Us ->
  (forall i y, nth_error Tas i = Some (TVar y) -> ok_t G' (σ y)) ->
  matches Ps Tms (ren (shift (out_size D Tas))) (minst D Tas Tms)
          (sift (length Dm) (combine (arg_bodies D Tas) Us)) ->
  matches (map (pmap (subst σ)) Ps) (map (subst τ) Tms) (ren (shift (out_size D' Tas')))
          (minst D' Tas' (map (subst τ) Tms))
          (sift (length Dm) (combine (arg_bodies D' Tas') (map (subst (up (length Dm) ζ)) Us))).
Proof.
  intros HlP HlT HlU Hv [Hinf [Hexp Hpairs]].
  pose proof lenD' as HD.
  assert (Hkey : forall x, subst (minst D' Tas' (map (subst τ) Tms)) (up (length Dm) ζ x) =
                           subst τ (minst D Tas Tms x))
    by (intros x; rewrite <- HlT; apply minst_subst; exact HD).
  split; [|split].
  - (* every inferred argument occurs in a sifted parameter type *)
    intros j Hj; rewrite nth_error_map in Hj.
    destruct (nth_error Ps j) as [[|P]|] eqn:EP; cbn in Hj; try discriminate.
    assert (Hjl : j < length Dm) by (rewrite <- HlP; apply nth_error_Some; congruence).
    destruct (Hinf j EP) as [R [U [Hin Hocc]]].
    apply In_sift in Hin as [i [HR [HU Hk]]].
    assert (Hil : i < length (arg_bodies D' Tas')).
    { unfold arg_bodies; rewrite length_map, length_seq, length_map, HlU.
      apply nth_error_Some; congruence. }
    destruct (nth_error (arg_bodies D' Tas') i) as [R'|] eqn:HR'; [|apply nth_error_None in HR'; lia].
    exists R', (subst (up (length Dm) ζ) U); split.
    + apply In_sift; exists i; split; [exact HR'|split].
      * rewrite nth_error_map, HU; reflexivity.
      * rewrite keep_subst; exact Hk.
    + destruct U as [k|Du C Xs].
      * simpl in Hocc; apply Nat.eqb_eq in Hocc; subst k.
        cbn [subst]; rewrite up_lt by auto; simpl; apply Nat.eqb_refl.
      * rewrite body_subst_ex, grp_len_subst_ex; change (grp_len (TEx Du C Xs)) with (length Du) in *.
        rewrite (proj2 (var_occurs_subst _ _ _ (fixes_up (length Du) _ _ (fixes_up_lt _ ζ _ Hjl)))).
        exact Hocc.
  - (* explicit arguments *)
    intros i P T HP HT.
    apply nth_error_map_inv in HP as [[|P0] [HP0 E]]; cbn in E; [discriminate|]; injection E as ->.
    apply nth_error_map_inv in HT as [T0 [HT0 ->]].
    rewrite (Hexp _ _ _ HP0 HT0), subst_ren, ren_subst; apply subst_ext; intros y; cbv beta.
    unfold out_size; rewrite HD; apply otau_G.
  - (* each sifted argument matches *)
    intros R' U' Hin; apply In_sift in Hin as [i [HR' [HU' Hk']]].
    apply nth_error_map_inv in HU' as [U [HU ->]].
    rewrite keep_subst in Hk'.
    rewrite nth_error_arg_bodies, nth_error_map in HR'.
    destruct (nth_error Tas i) as [T|] eqn:HT; cbn [option_map] in HR'; [|discriminate].
    injection HR' as <-.
    assert (HR : nth_error (arg_bodies D Tas) i = Some (ren (place_arg D Tas i) (body T)))
      by (rewrite nth_error_arg_bodies, HT; reflexivity).
    assert (Hi' : nth i Tas' (TVar 0) = subst σ T)
      by (apply nth_error_nth; rewrite nth_error_map, HT; reflexivity).
    destruct (Hpairs _ _ (proj2 (In_sift _ _ _ _ _) (ex_intro _ i (conj HR (conj HU Hk')))))
      as [Ts' [HlTs Hsdr]].
    destruct T as [y|Di C Vs].
    + (* the argument has a type variable [y]: SD-X before, SD-X or SD-Var after *)
      cbn [body ren] in Hsdr; apply sdr_var_inv in Hsdr.
      destruct U as [k|Du C2 Xs]; [|cbn [body subst] in Hsdr; discriminate].
      cbn [body grp_len grp length] in HlTs, Hsdr |- *.
      destruct Ts' as [|? ?]; [|discriminate].
      cbn [subst] in Hsdr; unfold cons_n in Hsdr; cbn [length] in Hsdr.
      destruct (Nat.ltb_spec k 0); [lia|]; rewrite Nat.sub_0_r in Hsdr.
      unfold minst, cons_n in Hsdr; destruct (Nat.ltb_spec k (length Tms)) as [Hkl|Hkl].
      { rewrite keep_var_lt in Hk' by lia; discriminate. }
      injection Hsdr as Ek; rewrite place_rcv_shift in Ek.
      unfold place_arg in Ek; rewrite (nth_error_nth Tas i (TVar 0) HT) in Ek; cbv zeta in Ek.
      unfold grp_len in Ek; cbn [grp length] in Ek.
      destruct (Nat.ltb_spec y 0); [lia|]; unfold out_size in Ek.
      assert (Ek' : k - length Dm = length D + y) by lia.
      assert (EU : subst (up (length Dm) ζ) (TVar k) = ren (shift (length Dm + length D)) (σ y)).
      { cbn [subst]; rewrite up_ge by lia; rewrite up_ge by lia; rewrite ren_ren.
        replace (k - length Dm - length D) with y by lia.
        apply ren_ext; intros; unfold shift; lia. }
      rewrite EU; cbn [subst] in Hi' |- *.
      destruct (σ y) as [z|Δ C2 Ws] eqn:Hσ.
      * exists []; split; [reflexivity|].
        cbn [body ren subst].
        replace (cons_n [] (minst D' Tas' (map (subst τ) Tms)) (shift (length Dm + length D) z))
          with (TVar (place_arg D' Tas' i z)); [apply SDR_X|].
        unfold minst, cons_n; cbn [length]; rewrite length_map, HlT; unfold shift; ltb_split; try lia.
        rewrite place_rcv_shift; unfold place_arg; rewrite Hi'; cbv zeta; unfold grp_len; cbn [grp length].
        ltb_split; try lia; unfold out_size; rewrite HD; f_equal; lia.
      * exists (map (fun j => TVar (args_size (skipn (S i) Tas') + j)) (seq 0 (length Δ))); split.
        { rewrite grp_len_ren, length_map, length_seq; reflexivity. }
        rewrite body_ren; cbn [body]; change (grp_len (TEx Δ C2 Ws)) with (length Δ).
        rewrite subst_ren.
        rewrite (subst_ext (TEx [] C2 Ws) _ (fun x => TVar (place_arg D' Tas' i x))).
        { rewrite <- ren_as_subst, ren_TEx; cbn [map length]; apply SDR_N, sd_refl.
          rewrite length_map; apply ok_ex_arity with G' Δ; rewrite <- Hσ; eapply Hv; eauto. }
        intros x; cbv beta; unfold cons_n at 1; rewrite length_map, length_seq.
        destruct (lt_dec x (length Δ)).
        -- rewrite upren_lt by auto; ltb_split; unfold rng, entry, bnd in *; try lia.
           rewrite nth_tvars by auto.
           unfold place_arg; rewrite Hi'; cbv zeta; unfold grp_len; cbn [grp].
           ltb_split; unfold rng, entry, bnd in *; try lia; reflexivity.
        -- rewrite upren_ge by (unfold rng, entry, bnd in *; lia).
           unfold shift; ltb_split; unfold rng, entry, bnd in *; try lia.
           unfold minst, cons_n; rewrite length_map, HlT; ltb_split; try lia.
           rewrite place_rcv_shift; unfold place_arg; rewrite Hi'; cbv zeta; unfold grp_len; cbn [grp].
           ltb_split; unfold rng, entry, bnd in *; try lia.
           unfold out_size; rewrite length_map; f_equal; lia.
    + (* the argument has an existential type: substitute in the ≺: premise *)
      cbn [body] in Hsdr; rewrite ren_TEx in Hsdr; cbn [map length] in Hsdr.
      destruct (sdr_ex_inv _ _ _ _ Hsdr) as [C' [Xs [Etgt Hsd]]].
      destruct U as [k|Du C3 Xs3].
      * cbn [body grp_len grp length] in HlTs, Etgt; destruct Ts' as [|? ?]; [|discriminate].
        cbn [subst] in Etgt; unfold cons_n in Etgt; cbn [length] in Etgt.
        destruct (Nat.ltb_spec k 0); [lia|]; rewrite Nat.sub_0_r in Etgt.
        unfold minst, cons_n in Etgt; destruct (Nat.ltb_spec k (length Tms)).
        -- rewrite keep_var_lt in Hk' by lia; discriminate.
        -- discriminate.
      * exists (map (subst τ) Ts'); split.
        { rewrite length_map, HlTs; symmetry; apply grp_len_subst_ex. }
        rewrite (body_subst_ex (up (length Dm) ζ) Du C3 Xs3), subst_subst.
        change (grp_len (TEx Du C3 Xs3)) with (length Du) in HlTs; rewrite <- HlTs.
        rewrite (subst_ext (body (TEx Du C3 Xs3)) _ (fun x => subst τ (cons_n Ts' (minst D Tas Tms) x)))
          by (apply cons_n_up; exact Hkey).
        rewrite <- subst_subst, Etgt.
        rewrite (body_subst_ex σ Di C Vs).
        change (length Di) with (grp_len (TEx Di C Vs)).
        rewrite <- (subst_place_arg σ D D' Tas HD i (TEx Di C Vs)) by (auto; apply grp_len_subst_ex).
        cbn [body]; rewrite ren_TEx; cbn [map length]; rewrite !subst_TEx; cbn [map length].
        apply SDR_N; exact (sd_subst Hsc _ _ _ Hsd [] (up 0 τ) (smorph_nil _)).
Qed.

(** The T-Invk case of [typing_subst], with the same six conclusions: the
    substituted call is typed by T-Invk, with type arguments
    [map (subst τ) Tms]. *)
Lemma invk_subst G Γ G' e C Ts m Dm Us U Ps es Tms :
  wfs G G' σ ->
  typing G' (map (subst σ) Γ) (etsubst σ e) (TEx D' C (map (subst ζ) Ts)) [] ->
  mtype m (C, Ts) (Dm, Us, U) ->
  (forall i P, nth_error Ps i = Some P -> ok_p G P) ->
  length Ps = length Dm -> length Tms = length Dm ->
  length Tas = length es -> length Us = length es ->
  (forall i ei Ti, nth_error es i = Some ei -> nth_error Tas i = Some Ti ->
     typing G' (map (subst σ) Γ) (etsubst σ ei) (subst σ Ti) []) ->
  (forall i y, nth_error Tas i = Some (TVar y) -> ok_t G' (σ y)) ->
  matches Ps Tms (ren (shift (out_size D Tas))) (minst D Tas Tms)
          (sift (length Dm) (combine (arg_bodies D Tas) Us)) ->
  (forall i R Ui, nth_error (arg_bodies D Tas) i = Some R -> nth_error Us i = Some Ui ->
     st (out_ctx D Tas ++ G) (Some R) (Some (subst (minst D Tas Tms) Ui))) ->
  (forall i l u T, nth_error Dm i = Some (l, u) -> nth_error Tms i = Some T ->
     st (out_ctx D Tas ++ G) (bsubst (minst D Tas Tms) l) (Some T) /\
     st (out_ctx D Tas ++ G) (Some T) (bsubst (minst D Tas Tms) u)) ->
  exists T' Ds' τ',
    typing G' (map (subst σ) Γ) (etsubst σ (EInvk e m Ps es)) T' Ds' /\
    (ok_ctx G (out_ctx D Tas) -> ok_ctx G' Ds') /\
    smorph (out_ctx D Tas ++ G) (Ds' ++ G') τ' /\
    (forall x, τ' (size (out_ctx D Tas) + x) = ren (shift (size Ds')) (σ x)) /\
    st (Ds' ++ G') (Some T') (Some (subst τ' (subst (minst D Tas Tms) U))) /\
    (out_ctx D Tas = [] -> Ds' = [] /\ T' = subst σ (subst (minst D Tas Tms) U)).
Proof.
  intros Hw Hty0 Hm HPs HlenP HlenTms HTas HUs Hes Hv Hmatch Hargs Hb.
  pose proof Hw as [Hsm [Hok _]].
  pose proof lenD' as HD.
  pose proof (mtype_subst _ _ _ Hm ζ) as Hm1; cbn [sig_subst nsubst fst snd] in Hm1.
  assert (Hkey' : forall x, subst (minst D' Tas' (map (subst τ) Tms)) (up (length Dm) ζ x) =
                            subst τ (minst D Tas Tms x))
    by (intros x; rewrite <- HlenTms; apply minst_subst; exact HD).
  assert (Hkey : forall t, subst (minst D' Tas' (map (subst τ) Tms)) (subst (up (length Dm) ζ) t) =
                           subst τ (subst (minst D Tas Tms) t))
    by (intros t; rewrite !subst_subst; apply subst_ext; exact Hkey').
  pose proof (smorph_otau G G' σ D Tas Hsm) as Hs'.
  exists (subst (minst D' Tas' (map (subst τ) Tms)) (subst (up (length Dm) ζ) U)), (out_ctx D' Tas'), τ.
  split; [|split; [|split; [|split; [|split]]]].
  - cbn [etsubst].
    eapply T_Invk with (Tas := Tas') (Tms := map (subst τ) Tms); [exact Hty0 | exact Hm1 | ..].
    + intros i P HP; apply nth_error_map_inv in HP as [P0 [HP0 ->]].
      destruct P0 as [|T0]; cbn; [exact I|].
      exact (ok_t_subst Hsc Hpc _ _ (HPs _ _ HP0) _ _ Hw).
    + rewrite !length_map; auto.
    + rewrite !length_map; auto.
    + rewrite !length_map; auto.
    + rewrite !length_map; auto.
    + intros i ei Ti Hei HTi.
      apply nth_error_map_inv in Hei as [e0 [He0 ->]].
      apply nth_error_map_inv in HTi as [T0 [HT0 ->]]; eapply Hes; eauto.
    + rewrite length_map; apply matches_subst with G'; auto; congruence.
    + intros i R Ui HR HUi.
      rewrite nth_error_arg_bodies, nth_error_map in HR.
      destruct (nth_error Tas i) as [T|] eqn:HT; cbn [option_map] in HR; [|discriminate].
      injection HR as <-.
      apply nth_error_map_inv in HUi as [U0 [HU0 ->]].
      assert (HR0 : nth_error (arg_bodies D Tas) i = Some (ren (place_arg D Tas i) (body T)))
        by (rewrite nth_error_arg_bodies, HT; reflexivity).
      pose proof (st_subst Hsc _ _ _ (Hargs _ _ _ HR0 HU0) _ _ Hs') as H.
      cbn [bsubst bmap option_map] in H.
      rewrite Hkey; eapply ST_Tran; [apply (arg_sub σ D D' Tas HD); exact HT | exact H].
    + intros i l u T Hi HT.
      apply nth_error_map_inv in Hi as [[l0 u0] [Hi E]]; unfold esubst, emap in E; cbn [fst snd] in E.
      injection E as -> ->.
      apply nth_error_map_inv in HT as [T0 [HT0 ->]].
      destruct (Hb _ _ _ _ Hi HT0) as [Hl Hu].
      pose proof (st_subst Hsc _ _ _ Hl _ _ Hs') as Hlo.
      pose proof (st_subst Hsc _ _ _ Hu _ _ Hs') as Hup.
      change (bmap (subst (up (length Dm) ζ)) l0) with (bsubst (up (length Dm) ζ) l0).
      change (bmap (subst (up (length Dm) ζ)) u0) with (bsubst (up (length Dm) ζ) u0).
      rewrite bsubst_bsubst in Hlo, Hup; rewrite !bsubst_bsubst.
      rewrite (bsubst_ext _ (fun x => subst τ (minst D Tas Tms x)) l0 Hkey').
      rewrite (bsubst_ext _ (fun x => subst τ (minst D Tas Tms x)) u0 Hkey').
      split; [exact Hlo | exact Hup].
  - intros Hctx; apply ok_out_subst with G; auto.
  - exact Hs'.
  - intros x; rewrite !size_out; unfold out_size; rewrite HD; apply otau_G.
  - rewrite Hkey; apply ST_SE, SE_Refl.
  - intros E; unfold out_ctx in E; apply app_eq_nil in E as [_ E]; discriminate.
Qed.

End Invk.

(** ** The lemma *)

Ltac nil_out Hm :=
  split; [intros _; exact I|split; [exact Hm|split;
    [intros x; cbn [size]; rewrite ren_shift0; reflexivity|split; [apply ST_SE, SE_Refl|auto]]]].

(** TameFJ Lemma 21, restated (gap 5; see the top of this file):
    substitution preserves typing, for a substitution [σ] that keeps
    variables within their bounds and sends them to well-formed types.  The
    conclusions, in order:
    - [etsubst σ e] has some type [T'] with output context [Ds'];
    - [Ds'] is well formed if [Ds] was;
    - [τ], from the old output's scope to the new one's, keeps variables
      within their bounds;
    - [τ] agrees with [σ] on [G]'s variables, moved past [Ds'];
    - [T'] is a subtype of [τ T];
    - an empty output context stays empty, and then [T'] is [σ T].
    By induction on the typing derivation; [invk_subst] is the T-Invk
    case. *)
Theorem typing_subst G Γ e T Ds :
  typing G Γ e T Ds ->
  forall G' σ,
    ok_env G Γ ->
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
Proof.
  induction 1 as [G Γ n T Hn
                 | G Γ C Ts fs Us es Hokn Hf HUs Hes Hft Hty IHty
                 | G Γ e f D C Ts T He IHe Hf
                 | G Γ e U T Ds He IHe Hs Hctx HokT
                 | G Γ e D C Ts m Dm Us U Ps es Tas Tms He IHe Hm HPs HlenP HlenTms HTas HUs
                     Hes IHes Hmatch Hargs Hb];
    intros G' σ HΓ Hsm Hok HG';
    pose proof (wfs_intro Hsc G G' σ Hsm Hok HG') as Hw.
  - (* T_Var: Γ is substituted too, so x has type σ T; no output. *)
    exists (subst σ T), [], σ; split; [|nil_out Hsm].
    apply T_Var; rewrite nth_error_map, Hn; reflexivity.
  - (* T_New: the field types are substituted ([ftype_subst]), and each
       argument, typed with no output, keeps its substituted type. *)
    assert (E : subst σ (TEx [] C Ts) = TEx [] C (map (subst σ) Ts)).
    { rewrite subst_TEx; cbn [map length]; f_equal.
      apply map_ext; intros; apply subst_ext, up_0. }
    exists (subst σ (TEx [] C Ts)), [], σ; split; [|nil_out Hsm].
    pose proof (ok_t_subst Hsc Hpc _ _ Hokn _ _ Hw) as Hokn'.
    rewrite E in Hokn' |- *; cbn [etsubst].
    apply T_New with fs (map (subst σ) Us); auto; try (rewrite length_map; auto).
    + intros i f U Hfi HU; apply nth_error_map_inv in HU as [U0 [HU ->]].
      exact (ftype_subst _ _ _ (Hft _ _ _ Hfi HU) σ).
    + intros i e U Hei HU.
      apply nth_error_map_inv in Hei as [e0 [He0 ->]].
      apply nth_error_map_inv in HU as [U0 [HU0 ->]].
      destruct (IHty _ _ _ He0 HU0 G' σ HΓ Hsm Hok HG') as [T' [Ds' [τ [Hty' [_ [_ [_ [_ Hnil]]]]]]]].
      destruct (Hnil eq_refl) as [-> ->]; exact Hty'.
  - (* T_Field: the receiver has no output, so its type is σ ∃Δ.C<T̄>
       exactly; the field's group Δ is substituted under [up], and τ is
       [up (length D) σ]. *)
    destruct (IHe G' σ HΓ Hsm Hok HG') as [T0' [Ds0' [τ0 [Hty0 [_ [_ [_ [_ Hnil]]]]]]]].
    destruct (Hnil eq_refl) as [-> ->]; rewrite subst_TEx in Hty0.
    exists (subst (up (length D) σ) T), [map (esubst (up (length D) σ)) D], (up (length D) σ).
    split; [|split; [|split; [|split; [|split]]]].
    + cbn [etsubst]; eapply T_Field; [exact Hty0|].
      exact (ftype_subst _ _ _ Hf (up (length D) σ)).
    + intros [_ HD]; split; [exact I|]; cbn [app] in *.
      exact (ok_rng_subst Hsc Hpc _ _ HD _ _ Hw).
    + exact (smorph_up Hsc D G G' σ Hsm).
    + intros x; cbn [size]; rewrite length_map, !Nat.add_0_r.
      unfold up; ltb_split; unfold rng, entry, bnd in *; [lia|].
      f_equal; f_equal; lia.
    + apply ST_SE, SE_Refl.
    + intros E; discriminate.
  - (* T_Subs: T-Subs closes the output again.  The induction hypothesis
       gives T' <: τ U, and substitution preserves U <: T ([st_subst]). *)
    destruct (IHe G' σ HΓ Hsm Hok HG') as [T' [Ds' [τ [Hty' [Hctx' [Hm' [Hτ [Hst' _]]]]]]]].
    exists (subst σ T), [], σ; split; [|nil_out Hsm].
    eapply T_Subs; [exact Hty' | | apply Hctx'; exact Hctx
                   | exact (ok_t_subst Hsc Hpc _ _ HokT _ _ Hw)].
    eapply ST_Tran; [exact Hst'|].
    pose proof (st_subst Hsc _ _ _ Hs _ _ Hm') as H.
    cbn [bsubst bmap option_map] in H.
    replace (ren (shift (size Ds')) (subst σ T)) with (subst τ (ren (shift (size Ds)) T)); [exact H|].
    rewrite subst_ren, ren_subst; apply subst_ext; intros x; apply Hτ.
  - (* T_Invk: the receiver and arguments have no output, so their types
       are substituted exactly; [invk_subst] does the rest. *)
    destruct (IHe G' σ HΓ Hsm Hok HG') as [T0' [Ds0' [τ0 [Hty0 [_ [_ [_ [_ Hnil]]]]]]]].
    destruct (Hnil eq_refl) as [-> ->]; rewrite subst_TEx in Hty0.
    apply (invk_subst σ D Tas G Γ G' e C Ts m Dm Us U Ps es Tms); auto.
    + intros i ei Ti Hei HTi.
      destruct (IHes _ _ _ Hei HTi G' σ HΓ Hsm Hok HG') as [T' [Ds' [τ [Hty' [_ [_ [_ [_ Hn]]]]]]]].
      destruct (Hn eq_refl) as [-> ->]; exact Hty'.
    + intros i y Hi; apply Hok.
      assert (Hil : i < length es) by (rewrite <- HTas; apply nth_error_Some; congruence).
      destruct (nth_error es i) as [ei|] eqn:Hei; [|apply nth_error_None in Hei; lia].
      exact (typing_nil_var _ _ _ _ (Hes _ _ _ Hei Hi) HΓ).
Qed.

End Facts.

(** The lemma for a well-formed class table. *)
Corollary typing_subst_ok :
  CT_ok ->
  forall G Γ e T Ds, typing G Γ e T Ds ->
  forall G' σ,
    ok_env G Γ ->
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
Proof.
  intros Hct; exact (typing_subst (CT_super_closed Hct) (CT_params_closed Hct)
                       (CT_fields_closed Hct) (CT_methods_closed Hct) (CT_Object Hct)).
Qed.
