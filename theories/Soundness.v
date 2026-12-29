(** * The soundness theorems (Appendix B of the dissertation)

    Progress and subject reduction, stated as [progress] and
    [subject_reduction] and proved as [progress_holds] and
    [subject_reduction_holds], then [type_soundness], which combines them.
    All assume only the class table [CT], which [CT_ok] says is well formed. *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Variance Subtyping SubtypingFacts Lookup
  Wellform WellformFacts UBound WellformSubst Typing TypingFacts ClassTableFacts
  TypingSubst LookupFacts MatchFacts Inversion Closing MethodBody Reduction InvkFacts.

(** Theorem (Progress).  If ∅; ∅ ⊢ e : T | Δ, then e ↦ e' or e is a value. *)
Definition progress : Prop :=
  CT_ok -> forall e T Ds, typing nil nil e T Ds -> value e \/ exists e', step e e'.

(** Theorem (Subject Reduction).  If ∅; ∅ ⊢ e : T | ∅ and e ↦ e', then
    ∅; ∅ ⊢ e' : T | ∅. *)
Definition subject_reduction : Prop :=
  CT_ok -> forall e e' T, typing nil nil e T nil -> step e e' -> typing nil nil e' T nil.

(** ** Small facts *)

Lemma ok_env_nil : ok_env [] [].
Proof. intros [|n] T H; discriminate. Qed.

Lemma smorph_id G : smorph G G TVar.
Proof.
  intros x l u Hx; rewrite !bsubst_var.
  split; [eapply ST_LBound|eapply ST_UBound]; exact Hx.
Qed.

(** Replacing one element of a list. *)
Lemma nth_error_mid {A} (l1 l2 : list A) a b i x :
  nth_error (l1 ++ b :: l2) i = Some x ->
  (i = length l1 /\ x = b /\ nth_error (l1 ++ a :: l2) i = Some a) \/
  nth_error (l1 ++ a :: l2) i = Some x.
Proof.
  intros H; destruct (lt_eq_lt_dec i (length l1)) as [[Hlt| ->]|Hgt].
  - right; rewrite nth_error_app1 in * by auto; exact H.
  - left; rewrite nth_error_app2 in * by lia; rewrite Nat.sub_diag in *; cbn in *.
    injection H as <-; auto.
  - right; rewrite nth_error_app2 in * by lia.
    destruct (i - length l1) as [|k] eqn:E; [lia|]; cbn in *; exact H.
Qed.

(** ** Subject reduction *)

(** Subject reduction for any output context, in the shape of
    [typing_subst]: the reduct's type, in its output context, is a
    subtype of the old type with the old output context instantiated.

    Why the theorem needs this more general form: an expression's typing
    can have a non-empty output context, the groups that typing it opened
    (wildcard capture).  T-Field, for example, types [e.f] with output
    [[D]], where ∃D.C<Ts> is [e]'s type.  When [e.f] reduces, the reduct
    may open different groups, or none.  [sr_res e' T Ds] says: [e'] has
    some type [T'] with some output [Ds'], and a substitution [τ] that
    keeps variables within their bounds ([smorph]) maps the old output's
    variables into the new one, with [T'] <: τ(T).  For an empty output
    context it is plain subject reduction ([sr_res_nil]). *)
Definition sr_res (e' : exp) (T : typ) (Ds : list rng) : Prop :=
  exists T' Ds' τ, typing [] [] e' T' Ds' /\ (ok_ctx [] Ds -> ok_ctx [] Ds') /\
    smorph (Ds ++ []) (Ds' ++ []) τ /\ st (Ds' ++ []) (Some T') (Some (subst τ T)).

Section SR.

Hypothesis Hct : CT_ok.

(** The reduct has exactly the old type and output: take τ the identity. *)
Lemma sr_res_refl e' T Ds : typing [] [] e' T Ds -> sr_res e' T Ds.
Proof.
  intros H; exists T, Ds, TVar; split; [exact H|split; [auto|split; [apply smorph_id|]]].
  rewrite subst_var; apply ST_SE, SE_Refl.
Qed.

(** [sr_res] survives the uses of T-Subs that end the old derivation,
    as the inversion lemmas ([inv_field], ...) report them with
    [subsumes]: subsumption empties the output context, and the reduct's
    type is a subtype of the subsumed type by transitivity. *)
Lemma sr_res_subs e' T0 Ds0 Ds T : sr_res e' T0 Ds0 -> subsumes [] Ds0 T0 Ds T -> sr_res e' T Ds.
Proof.
  intros Hr [[-> ->]|[-> [Hst [Hc0 HokT]]]]; [exact Hr|].
  destruct Hr as [T' [Ds' [τ [Hty [Hc [Hm Hs]]]]]].
  apply sr_res_refl.
  apply T_Subs with (U := T') (Ds := Ds'); [exact Hty| |apply Hc, Hc0|exact HokT].
  pose proof (st_subst (CT_super_closed Hct) _ _ _ Hst _ _ Hm) as H.
  cbn [bsubst bmap option_map] in H.
  rewrite (closed0_ren T), (closed0 T) in H by exact HokT.
  rewrite (closed0_ren T) by exact HokT.
  eapply ST_Tran; [exact Hs|exact H].
Qed.

(** With an empty output context, [sr_res] gives the reduct the old type,
    by one use of T-Subs. *)
Lemma sr_res_nil e e' T : typing [] [] e T [] -> sr_res e' T [] -> typing [] [] e' T [].
Proof.
  intros H0 [T' [Ds' [τ [Hty [Hc [_ Hs]]]]]].
  pose proof (typing_nil_ok _ _ _ _ H0 ok_env_nil) as HokT.
  apply T_Subs with (U := T') (Ds := Ds'); [exact Hty| |apply Hc; exact I|exact HokT].
  rewrite (closed0_ren T) by exact HokT; rewrite (closed0 T) in Hs by exact HokT; exact Hs.
Qed.

(** Subject reduction in the general form, by induction on the reduction
    step.  Each case inverts the typing of the redex with an inversion
    lemma ([inv_field], [inv_new], [inv_invk] in [Inversion.v]), which
    returns the premises of the syntax-directed rule that typed it and,
    as [subsumes], the uses of T-Subs that followed; [sr_res_subs] then
    carries the result past those.
    - The two computation rules, R-Field and R-Invk, are the real work,
      done by [field_reduct] ([MethodBody.v]) and [invk_sr]
      ([InvkFacts.v]).
    - The four congruence rules reduce a subexpression: the induction
      hypothesis gives the subexpression's reduct its old type
      ([sr_res_nil]), and the same typing rule types the whole
      expression again. *)
Theorem sr_gen e e' : step e e' -> forall T Ds, typing [] [] e T Ds -> sr_res e' T Ds.
Proof.
  pose proof (CT_super_closed Hct) as Hsc.
  induction 1 as [C Ts vs fs i f v Hvs Hfs Hfi Hvi
                 | C Ts vs' vs m Ps e0 Dm' Us' U' Tms' Hvs' Hvs Hb Hmt' Hlv HlP HlT Hok' Hm'
                 | e e' f Hs IH
                 | C Ts es1 e e' es2 Hs IH
                 | e e' m Ps es Hs IH
                 | e m Ps es1 ei ei' es2 Hs IH]; intros T Ds Hty.
  - (* R-Field: new C<Ts>(vs).f ↦ vs_i.  The receiver is a value, so the
       field's value v has a subtype of the field's type, with the
       receiver's opened group D instantiated by witnesses τ
       ([field_reduct]).  The reduct's output context is empty. *)
    destruct (inv_field Hsc _ _ _ _ _ _ Hty) as [D [C0 [Ts0 [T0 [Hr [Hf Hsub]]]]]].
    eapply sr_res_subs; [|exact Hsub].
    destruct (field_reduct Hct [] C Ts vs f D C0 Ts0 T0 fs i v Hr Hf Hfs Hfi Hvi)
      as [U [τ [HtyU [Hm Hst]]]].
    exists U, [], τ; split; [exact HtyU|split; [intros _; exact I|split; [exact Hm|exact Hst]]].
  - (* R-Invk: a call on values reduces to the method body, with the
       arguments, [this] and the type arguments Tms' that R-Invk inferred
       substituted in.  [invk_sr] shows the body has R-Invk's result type,
       a subtype of T-Invk's result type with the opened groups closed by
       ρ.  This is where the gaps in the paper proofs are handled: the two
       inferences agree up to equivalence (gaps 1 and 7, sift's pinning),
       and R-Invk's type arguments are well formed (gap 8). *)
    destruct (inv_invk Hsc _ _ _ _ _ _ _ _ Hty) as [D [C0 [Ts0 [Dm [Us [U [Tas [Tms [Hp Hsub]]]]]]]]].
    eapply sr_res_subs; [|exact Hsub].
    destruct (invk_sr Hct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp Hvs Hb Hmt' HlT Hok' Hm')
      as [ρ [Hm [Hty' Hst]]].
    exists (subst (cons_n Tms' TVar) U'), [], ρ.
    split; [exact Hty'|split; [intros _; exact I|split; [exact Hm|exact Hst]]].
  - (* RC-Field: e.f ↦ e'.f because e ↦ e'.  T-Field typed e with an
       empty output; by the induction hypothesis the reduct e' has e's type,
       and T-Field
       types e'.f with the same type and output [D]. *)
    destruct (inv_field Hsc _ _ _ _ _ _ Hty) as [D [C0 [Ts0 [T0 [Hr [Hf Hsub]]]]]].
    eapply sr_res_subs; [|exact Hsub]; apply sr_res_refl.
    eapply T_Field; [exact (sr_res_nil _ _ _ Hr (IH _ _ Hr))|exact Hf].
  - (* RC-New-Arg: one argument of new C<Ts>(...) reduces.  T-New typed
       each argument with an empty output; the reduced one keeps its type
       (induction hypothesis), the others are unchanged ([nth_error_mid]
       tells them apart), and T-New types the new expression with the same
       type ∃∅.C<Ts>.  [inv_new] gives that type's subtyping to T directly
       (Hst), so no [sr_res_subs] is needed. *)
    destruct (inv_new Hsc _ _ _ _ _ _ _ Hty) as [fs [Us [Hok [Hfs [HlU [Hles [Hft [Htys [-> Hst]]]]]]]]].
    exists (TEx [] C Ts), [], TVar.
    split; [|split; [auto|split; [apply smorph_id|rewrite subst_var; exact Hst]]].
    apply T_New with fs Us; auto.
    + rewrite length_app in *; cbn [length] in *; lia.
    + intros i x U0 Hx HU0; destruct (nth_error_mid es1 es2 e e' i x Hx) as [[-> [-> Ho]]|Ho].
      * exact (sr_res_nil _ _ _ (Htys _ _ _ Ho HU0) (IH _ _ (Htys _ _ _ Ho HU0))).
      * exact (Htys _ _ _ Ho HU0).
  - (* RC-Inv-Recv: the receiver of a call reduces.  It keeps its type
       (induction hypothesis), and T-Invk's other premises are unchanged,
       so T-Invk types the call as before. *)
    destruct (inv_invk Hsc _ _ _ _ _ _ _ _ Hty) as [D [C0 [Ts0 [Dm [Us [U [Tas [Tms [Hp Hsub]]]]]]]]].
    eapply sr_res_subs; [|exact Hsub]; apply sr_res_refl.
    destruct Hp as [He [Hm [HPs [HlP [HlT [HTas [HUs [Hargs [Hmatch [Hargst Hbnd]]]]]]]]]].
    eapply T_Invk; [exact (sr_res_nil _ _ _ He (IH _ _ He))|exact Hm|exact HPs|exact HlP|exact HlT
                   |exact HTas|exact HUs|exact Hargs|exact Hmatch|exact Hargst|exact Hbnd].
  - (* RC-Inv-Arg: one argument of a call reduces.  As for RC-New-Arg:
       it keeps its type, the others are unchanged, and T-Invk types the
       call as before; only the lengths need recomputing. *)
    destruct (inv_invk Hsc _ _ _ _ _ _ _ _ Hty) as [D [C0 [Ts0 [Dm [Us [U [Tas [Tms [Hp Hsub]]]]]]]]].
    eapply sr_res_subs; [|exact Hsub]; apply sr_res_refl.
    destruct Hp as [He [Hm [HPs [HlP [HlT [HTas [HUs [Hargs [Hmatch [Hargst Hbnd]]]]]]]]]].
    eapply T_Invk; [exact He|exact Hm|exact HPs|exact HlP|exact HlT| | | |exact Hmatch|exact Hargst
                   |exact Hbnd].
    + rewrite length_app in *; cbn [length] in *; lia.
    + rewrite length_app in *; cbn [length] in *; lia.
    + intros i x Ti Hx HTi; destruct (nth_error_mid es1 es2 ei ei' i x Hx) as [[-> [-> Ho]]|Ho].
      * exact (sr_res_nil _ _ _ (Hargs _ _ _ Ho HTi) (IH _ _ (Hargs _ _ _ Ho HTi))).
      * exact (Hargs _ _ _ Ho HTi).
Qed.

End SR.

(** Theorem 5 of the dissertation; in TameFJ, Theorem 2 (Theorem 41 in its
    appendix).  Subject reduction, the empty-output case of [sr_gen]. *)
Theorem subject_reduction_holds : subject_reduction.
Proof.
  intros Hct e e' T Hty Hs.
  exact (sr_res_nil _ _ _ Hty (sr_gen Hct _ _ Hs _ _ Hty)).
Qed.


(** ** Progress *)

(** A list of expressions that each reduce or are values: all are values,
    or there is a first one that reduces.  Progress uses it for the
    arguments of [new] and of a method call: if they're all values, a
    computation rule may apply, and otherwise the congruence rule
    RC-New-Arg or RC-Inv-Arg reduces the first argument that can step.

    A proof by induction on the list, to step through after
    [value_new_cons]; the comments give the goal at the main points.
    [nth_error es i = Some e] says that [e] is element [i] of [es],
    counting from 0. *)
Lemma all_or_step es :
  (forall i e, nth_error es i = Some e -> value e \/ exists e', step e e') ->
  (forall i e, nth_error es i = Some e -> value e) \/
  exists es1 e e' es2, es = es1 ++ e :: es2 /\ step e e'.
Proof.
  induction es as [|e es IH].
  (* Two goals: the statement for the empty list [], and for e :: es,
     where IH is the statement for es (the induction hypothesis). *)
  - (* Case []. *)
    intros H.
    left.
    (* [left] chooses the first side of the \/.
       Goal: forall i e, nth_error [] i = Some e -> value e *)
    intros i x E.
    (* E : nth_error [] i = Some x, which is impossible.  [nth_error]
       computes by cases on i, so first split them. *)
    destruct i as [|i].
    + discriminate.   (* E : nth_error [] 0 = Some x computes to None = Some x *)
    + discriminate.   (* the same for i = S i *)
  - (* Case e :: es.
       H : forall i e0, nth_error (e :: es) i = Some e0 ->
             value e0 \/ exists e', step e0 e'
       Goal: (all of e :: es are values) \/ (some element steps) *)
    intros H.
    destruct (H 0 e eq_refl) as [Hv|[e' Hs]].
    (* H applied to element 0, the head e: e is a value (Hv), or it
       steps to some e' (Hs).  [eq_refl] proves nth_error (e :: es) 0 =
       Some e, which holds by computation. *)
    + (* The head is a value: Hv : value e.  Look at the tail with IH,
         whose premise holds because the tail's elements are elements of
         e :: es, one position further. *)
      assert (Hes : forall i x, nth_error es i = Some x -> value x \/ exists e', step x e').
      { intros i x Hx.
        exact (H (S i) x Hx). }
      destruct (IH Hes) as [Hall|[es1 [x [x' [es2 [Heq Hs]]]]]].
      * (* All of the tail are values:
           Hall : forall i e, nth_error es i = Some e -> value e.
           Then all of e :: es are. *)
        left.
        intros i x Hx.
        destruct i as [|i].
        -- (* Hx : nth_error (e :: es) 0 = Some x, so x is e. *)
           injection Hx as <-.
           exact Hv.
        -- (* Hx computes to nth_error es i = Some x. *)
           exact (Hall i x Hx).
      * (* Some element x of the tail steps: Heq : es = es1 ++ x :: es2
           and Hs : step x x'.  In e :: es, the same x comes after e :: es1. *)
        right.
        exists (e :: es1), x, x', es2.
        (* Goal: e :: es = (e :: es1) ++ x :: es2 /\ step x x' *)
        split.
        -- rewrite Heq.
           (* Goal: e :: es1 ++ x :: es2 = (e :: es1) ++ x :: es2,
              true by the definition of ++ *)
           reflexivity.
        -- exact Hs.
    + (* The head steps: Hs : step e e'.  It is the first element that
         steps, with nothing before it. *)
      right.
      exists [], e, e', es.
      (* Goal: e :: es = [] ++ e :: es /\ step e e' *)
      split.
      * reflexivity.
      * exact Hs.
Qed.

Section Progress.

Hypothesis Hct : CT_ok.

(** Progress, case R-Field: a field of a value is one of its fields. *)
Lemma field_progress C Ts vs f D C0 Ts0 T :
  typing [] [] (ENew C Ts vs) (TEx D C0 Ts0) [] -> ftype f (C0, Ts0) T ->
  (forall i v, nth_error vs i = Some v -> value v) ->
  exists e', step (EField (ENew C Ts vs) f) e'.
Proof.
  intros Hty Hf Hvs.
  destruct (inv_new (CT_super_closed Hct) _ _ _ _ _ _ _ Hty)
    as [fs [Us [_ [Hfs [_ [Hles _]]]]]].
  destruct (value_typing Hct _ _ _ _ _ _ Hty) as [_ [D' [C' [Us' [Ws [E [_ [_ Hsd]]]]]]]].
  injection E as <- <- <-.
  pose proof (ftype_subst (CT_super_closed Hct) (CT_fields_closed Hct) _ _ _ Hf (pack Ws 0)) as Hf'; unfold nsubst in Hf'; cbn [fst snd] in Hf'.
  pose proof (sd_fields Hct _ _ _ Hsd _ _ Hf' fs Hfs) as Hin.
  apply In_nth_error in Hin as [i Hi].
  destruct (nth_error_lt_some fs vs i f ltac:(lia) Hi) as [v Hv].
  exists v; exact (R_Field C Ts vs fs i f v Hvs Hfs Hi Hv).
Qed.

(** Progress, by induction on the typing derivation.  The contexts are
    generalized to [G] and [Γ] with equations [G = []] and [Γ = []], for
    the reason [inv_field] uses [remember]: induction on
    [typing [] [] e T Ds] would forget that the contexts are empty.  One
    case per typing rule:
    - T-Var: impossible, since Γ is empty.
    - T-New: the arguments are all values, so new C<Ts>(...) is a value,
      or the first that isn't steps (RC-New-Arg); [all_or_step] splits
      the two.
    - T-Field: the receiver is a value, and R-Field applies
      ([field_progress]), or it steps (RC-Field).
    - T-Subs: the induction hypothesis, since T-Subs doesn't change [e].
    - T-Invk: the receiver steps (RC-Inv-Recv), or it is a value and an
      argument steps (RC-Inv-Arg), or all are values and R-Invk applies
      ([invk_progress] in [InvkFacts.v], which must also choose
      well-formed type arguments, gap 8). *)
Lemma progress_gen G Γ e T Ds : typing G Γ e T Ds -> G = [] -> Γ = [] ->
  value e \/ exists e', step e e'.
Proof.
  induction 1 as [G Γ n T Hn
                 | G Γ C Ts fs Us es Hokn Hf HUs Hes Hft Hty IHty
                 | G Γ e f D C Ts T He IHe Hf
                 | G Γ e U T Ds He IHe Hs Hctx HokT
                 | G Γ e D C Ts m Dm Us U Ps es Tas Tms He IHe Hm HPs HlenP HlenTms HTas HUs
                     Hes IHes Hmatch Hargs Hb];
    intros EG EΓ; subst G Γ.
  - (* T-Var: Hn : nth_error [] n = Some T is impossible. *)
    destruct n; discriminate Hn.
  - (* T-New.  [all_or_step]'s premise (each argument is a value or
       steps) comes from the induction hypothesis on the arguments'
       typings. *)
    destruct (all_or_step es) as [Hall|[es1 [x [x' [es2 [-> Hs]]]]]].
    + intros i x Hx; destruct (nth_error_lt_some es Us i x ltac:(lia) Hx) as [U HU].
      exact (IHty _ _ _ Hx HU eq_refl eq_refl).
    + (* All arguments are values: so is the expression. *)
      left; constructor; exact Hall.
    + (* Argument x steps: RC-New-Arg. *)
      right; eexists; apply RC_New_Arg; exact Hs.
  - (* T-Field: the receiver e is a value or steps. *)
    right; destruct (IHe eq_refl eq_refl) as [Hv|[e' Hs]].
    + (* e = new C'<Ts'>(vs): R-Field. *)
      destruct (value_inv _ Hv) as [C' [Ts' [vs [-> Hvs]]]].
      exact (field_progress _ _ _ _ _ _ _ _ He Hf Hvs).
    + (* e steps: RC-Field. *)
      eexists; apply RC_Field; exact Hs.
  - (* T-Subs: the induction hypothesis. *)
    exact (IHe eq_refl eq_refl).
  - (* T-Invk: the receiver e is a value or steps. *)
    right; destruct (IHe eq_refl eq_refl) as [Hv|[e' Hs]].
    + (* e = new C'<Ts'>(vs'): look at the arguments. *)
      destruct (value_inv _ Hv) as [C' [Ts' [vs' [-> Hvs']]]].
      destruct (all_or_step es) as [Hall|[es1 [x [x' [es2 [-> Hs]]]]]].
      * intros i x Hx; destruct (nth_error_lt_some es Tas i x ltac:(lia) Hx) as [Ti HTi].
        exact (IHes _ _ _ Hx HTi eq_refl eq_refl).
      * (* All arguments are values: R-Invk applies.  [invk_progress]
           takes T-Invk's premises bundled as [invk_prem]. *)
        apply (invk_progress Hct C' Ts' vs' m Ps es D C Ts Dm Us U Tas Tms); [|exact Hvs'|exact Hall].
        exact (conj He (conj Hm (conj HPs (conj HlenP (conj HlenTms (conj HTas (conj HUs
                 (conj Hes (conj Hmatch (conj Hargs Hb)))))))))).
      * (* Argument x steps: RC-Inv-Arg. *)
        eexists; apply RC_Inv_Arg; exact Hs.
    + (* e steps: RC-Inv-Recv. *)
      eexists; apply RC_Inv_Recv; exact Hs.
Qed.

End Progress.

(** Theorem 4 of the dissertation; in TameFJ, Theorem 1 (Theorem 42 in its
    appendix).  Progress, the case of [progress_gen] with empty contexts. *)
Theorem progress_holds : progress.
Proof.
  intros Hct e T Ds Hty.
  exact (progress_gen Hct _ _ _ _ _ Hty eq_refl eq_refl).
Qed.

(** ** Type soundness *)

(** Subject reduction, for any number of steps: by induction on them. *)
Lemma steps_typing : CT_ok -> forall e e' T,
  typing [] [] e T [] -> steps e e' -> typing [] [] e' T [].
Proof.
  intros Hct e e' T Hty Hs.
  induction Hs as [e | e e1 e' H Hs IH].
  - (* No steps: the expression is still e. *)
    exact Hty.
  - (* e steps to e1, and e1 to e' in the remaining steps.  Subject
       reduction types e1, and the induction hypothesis then types e'. *)
    apply IH.
    exact (subject_reduction_holds Hct _ _ _ Hty H).
Qed.

(** Type soundness: a well-typed closed expression never gets stuck.
    Whatever it has reduced to after any number of steps is a value or can
    take another step.  Subject reduction keeps the expression well typed,
    and progress applies to any well-typed closed expression.  (The papers
    state the two theorems and leave this consequence to the reader.)  It
    doesn't say that reduction ends: a method may call itself forever. *)
Theorem type_soundness : CT_ok -> forall e e' T,
  typing [] [] e T [] -> steps e e' -> value e' \/ exists e'', step e' e''.
Proof.
  intros Hct e e' T Hty Hs.
  pose proof (steps_typing Hct _ _ _ Hty Hs) as Hty'.
  (* Hty' : typing [] [] e' T [], which is what progress needs. *)
  exact (progress_holds Hct _ _ _ Hty').
Qed.
