(** * Lookup functions (Figure "Lookup Functions" of the dissertation)

    Each is a relation: it holds for at most one result, and for none when
    the paper's function is undefined. *)

From Stdlib Require Import List Arith.
Import ListNotations.
From VarJ Require Import Syntax ClassTable.

(** fields(C): the names of C's fields, inherited ones first. *)
Inductive fields : cname -> list fname -> Prop :=
| F_Obj : fields Object []
| F_Super C cd gs :
    CT C = Some cd ->
    fields (fst (csuper cd)) gs ->
    fields C (gs ++ map fst (cfields cd)).

(** ftype(f; C<Ts>).  [Ts] lives in some scope; the result lives there too. *)
Inductive ftype : fname -> ntyp -> typ -> Prop :=
| FT_Class f C Ts cd S :
    CT C = Some cd -> find f (cfields cd) = Some S ->
    length Ts = length (cparams cd) ->
    ftype f (C, Ts) (subst (inst Ts) S)
| FT_Super f C Ts cd T :
    CT C = Some cd -> find f (cfields cd) = None ->
    length Ts = length (cparams cd) ->
    ftype f (nsubst (inst Ts) (csuper cd)) T ->
    ftype f (C, Ts) T.

(** A method signature <Δ> Us → U.  [Us] and [U] live in the scope of the
    method's group Δ, inside the scope of the receiver's class type. *)
Definition msig : Type := (rng * list typ * typ)%type.

Definition sig_of (md : mdef) : msig := (mtparams md, margs md, mret md).

Definition sig_subst (σ : nat -> typ) (s : msig) : msig :=
  let '(Dm, Us, U) := s in
  (map (esubst (up (length Dm) σ)) Dm, map (subst (up (length Dm) σ)) Us,
   subst (up (length Dm) σ) U).

(** mtype(m; C<Ts>). *)
Inductive mtype : mname -> ntyp -> msig -> Prop :=
| MT_Class m C Ts cd md :
    CT C = Some cd -> find m (cmethods cd) = Some md ->
    length Ts = length (cparams cd) ->
    mtype m (C, Ts) (sig_subst (inst Ts) (sig_of md))
| MT_Super m C Ts cd s :
    CT C = Some cd -> find m (cmethods cd) = None ->
    length Ts = length (cparams cd) ->
    mtype m (nsubst (inst Ts) (csuper cd)) s ->
    mtype m (C, Ts) s.

(** mbody(m; C<Ts>) = x̄.e.  The parameters x̄ are positional, so only the
    body is returned: it lives in the scope of the method's group, inside
    the scope of [Ts]. *)
Inductive mbody : mname -> ntyp -> exp -> Prop :=
| MB_Class m C Ts cd md :
    CT C = Some cd -> find m (cmethods cd) = Some md ->
    length Ts = length (cparams cd) ->
    mbody m (C, Ts) (etsubst (up (length (mtparams md)) (inst Ts)) (mexp md))
| MB_Super m C Ts cd e :
    CT C = Some cd -> find m (cmethods cd) = None ->
    length Ts = length (cparams cd) ->
    mbody m (nsubst (inst Ts) (csuper cd)) e ->
    mbody m (C, Ts) e.
