(** * What a well-formed class table gives the lemmas

    The renaming and substitution lemmas take as hypotheses that a class's
    superclass, parameter bounds, field types and method signatures
    mention only its own type parameters (and the method's), and that
    Object is not declared.  Each follows from [CT_ok]: W-Cls and W-Meth
    check those types well formed in the class's (and method's) context,
    and a well-formed type mentions only the variables of its context. *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Subtyping SubtypingFacts Lookup Wellform WellformFacts
  Typing TypingFacts.

Lemma lookup_size G x : lookup G x <> None -> x < size G.
Proof.
  revert x; induction G as [|D G IH]; intros x H; simpl in *; [congruence|].
  destruct (Nat.ltb_spec x (length D)); [lia|].
  destruct (lookup G (x - length D)) eqn:E; [|simpl in H; congruence].
  assert (x - length D < size G) by (apply IH; congruence); lia.
Qed.

Lemma up_agree n k σ τ :
  (forall i, i < k -> σ i = τ i) -> forall i, i < n + k -> up n σ i = up n τ i.
Proof. intros H i Hi; unfold up; destruct (Nat.ltb_spec i n); auto; rewrite H by lia; auto. Qed.

(** A well-formed type mentions only the variables of its context. *)
Lemma ok_closed :
  (forall G T, ok_t G T -> closed_at (size G) T) /\
  (forall G C Ts, ok_n G C Ts -> forall i T, nth_error Ts i = Some T -> closed_at (size G) T) /\
  (forall G D, ok_rng G D -> forall i l u, nth_error D i = Some (l, u) ->
     closed_b (length D + size G) l /\ closed_b (length D + size G) u) /\
  (forall G B, ok_b G B -> closed_b (size G) B).
Proof.
  apply ok_mutind.
  - intros G x Hx σ τ H; simpl; apply H, lookup_size, Hx.
  - intros G D C Ts _ IHD _ IHN σ τ H; rewrite !subst_TEx; f_equal.
    + apply map_ext_in; intros [l u] Hin; apply In_nth_error in Hin as [i Hi].
      destruct (IHD _ _ _ Hi) as [Hl Hu]; unfold emap; cbn [fst snd]; f_equal.
      * destruct l as [l|]; cbn [bmap option_map]; [|reflexivity]; f_equal.
        apply Hl; apply up_agree; auto.
      * destruct u as [u|]; cbn [bmap option_map]; [|reflexivity]; f_equal.
        apply Hu; apply up_agree; auto.
    + apply map_ext_in; intros t Hin; apply In_nth_error in Hin as [i Hi].
      apply (IHN _ _ Hi); apply up_agree; auto.
  - intros G i T H; destruct i; discriminate.
  - intros G C Ts cd _ _ _ IH _ i T Hi; eapply IH; eauto.
  - intros G D _ IHl _ IHu _ _ i l u Hi; split; [eapply IHl | eapply IHu]; eauto.
  - intros G; exact I.
  - intros G T _ IH; exact IH.
Qed.

(** [ok_closed] for types, class types and ranges separately. *)
Lemma ok_t_closed G T : ok_t G T -> closed_at (size G) T.
Proof. exact (proj1 ok_closed G T). Qed.

Lemma ok_n_closed G C Ts : ok_n G C Ts ->
  forall i T, nth_error Ts i = Some T -> closed_at (size G) T.
Proof. exact (proj1 (proj2 ok_closed) G C Ts). Qed.

Lemma ok_rng_closed G D : ok_rng G D -> forall i l u, nth_error D i = Some (l, u) ->
  closed_b (length D + size G) l /\ closed_b (length D + size G) u.
Proof. exact (proj1 (proj2 (proj2 ok_closed)) G D). Qed.

Lemma size_crng cd : size [crng cd] = length (cparams cd).
Proof. cbn [size]; unfold crng; rewrite length_map; lia. Qed.

Lemma size_method Dm cd : size [Dm; crng cd] = length Dm + length (cparams cd).
Proof. cbn [size]; unfold crng; rewrite length_map; lia. Qed.

Section CTOk.

Hypothesis Hct : CT_ok.

Lemma CT_Object : CT Object = None.
Proof. exact (proj1 Hct). Qed.

Lemma CT_class_ok C cd : CT C = Some cd -> class_ok C cd.
Proof. intros HC; exact (proj1 (proj2 Hct) C cd HC). Qed.

Lemma CT_method_ok C cd m md :
  CT C = Some cd -> In (m, md) (cmethods cd) -> method_ok C cd m md.
Proof. intros HC Hin; exact (class_methods_ok (CT_class_ok C cd HC) m md Hin). Qed.

(** The class hierarchy has no cycles. *)
Lemma CT_acyclic C : Acc superclass C.
Proof. exact (proj1 (proj2 (proj2 Hct)) C). Qed.

(** No class has two fields with the same name, declared or inherited. *)
Lemma CT_fields_nodup C fs : fields C fs -> NoDup fs.
Proof. exact (proj1 (proj2 (proj2 (proj2 Hct))) C fs). Qed.

Lemma CT_super_closed : super_closed.
Proof.
  intros C cd t HC Hin; pose proof (class_super_ok (CT_class_ok C cd HC)) as HN.
  apply In_nth_error in Hin as [i Hi].
  rewrite <- size_crng; exact (ok_n_closed _ _ _ HN _ _ Hi).
Qed.

Lemma CT_params_closed : params_closed.
Proof.
  intros C cd i l u HC Hi; pose proof (class_params_ok (CT_class_ok C cd HC)) as HD.
  pose proof (ok_rng_closed _ _ HD _ _ _ Hi) as H.
  cbn [size] in H; unfold crng in H; rewrite length_map, Nat.add_0_r in H; exact H.
Qed.

Lemma CT_fields_closed : fields_closed.
Proof.
  intros C cd f S HC Hin; pose proof (class_fields_ok (CT_class_ok C cd HC)) as HF.
  rewrite <- size_crng; exact (ok_t_closed _ _ (HF _ _ Hin)).
Qed.

Lemma CT_methods_closed : methods_closed.
Proof.
  intros C cd m md HC Hin; pose proof (CT_method_ok C cd m md HC Hin) as Hmd.
  pose proof (meth_tparams_ok Hmd) as HD; pose proof (meth_ret_ok Hmd) as HU;
    pose proof (meth_args_ok Hmd) as HUs; cbv zeta; rewrite <- size_method.
  split; [|split].
  - apply Forall_forall; intros [l u] He; apply In_nth_error in He as [i Hi].
    pose proof (ok_rng_closed _ _ HD _ _ _ Hi) as H.
    rewrite size_method; cbn [size] in H; unfold crng in H; rewrite length_map, Nat.add_0_r in H.
    exact H.
  - apply Forall_forall; intros T HT; apply In_nth_error in HT as [i Hi].
    exact (ok_t_closed _ _ (HUs _ _ Hi)).
  - exact (ok_t_closed _ _ HU).
Qed.

End CTOk.
