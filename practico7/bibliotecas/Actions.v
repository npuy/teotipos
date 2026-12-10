(* Nicolas Pereira - 5.139.786-4 *)

(*******************************************************************
 * Este archivo especifica las acciones Como transformadores de estado.
 * LAS DEFINICIONES DADAS PUEDEN SER USADAS DIRECTAMENTE O CAMBIADAS.
 ******************************************************************)

Require Import State.

Parameter ctxt : context.

Section Actions.

  (* Ejercicio 7.2
     Definir un tipo Action que represente a las acciones read, write y chmod,
     introducidas en la tabla 1 de la sección 3.3 de [GBCL11]. *)

  Inductive Action :=
  | read (va : vadd)
  | write (va : vadd) (val : value)
  | chmod.

  (* Ejercicio 7.3
     Definir la semántica de las acciones read, write y chmod, formalizando las
     pre- y post-condiciones descriptas en la sección 3.3 de [GBCL11]. *)

  Definition os_accessible (va : vadd) : Prop :=
    ctxt_vadd_accessible ctxt va = true.

  Definition differ_at_most_memory (s s' : State) (ma : madd) : Prop :=
    active_os s' = active_os s /\
    aos_exec_mode s' = aos_exec_mode s /\
    aos_activity s' = aos_activity s /\
    oss s' = oss s /\
    hypervisor s' = hypervisor s /\
    forall ma' : madd, ma' <> ma -> memory s' ma' = memory s ma'.

  Definition Pre (s : State) (a : Action) : Prop :=
    match a with
    | read va =>
        os_accessible va /\
        aos_activity s = running /\
        exists ma : madd, va_mapped_to_ma s va ma /\
          exists pg : page, memory s ma = Some pg /\ is_RW (page_content pg)
    | write va val =>
        os_accessible va /\
        aos_activity s = running /\
        exists ma : madd, va_mapped_to_ma s va ma /\
          exists pg : page, memory s ma = Some pg /\ is_RW (page_content pg)
    | chmod =>
        aos_activity s = waiting /\
        exists o : os, oss s (active_os s) = Some o /\ hcall o = None
    end.

  Definition Post (s : State) (a : Action) (s' : State) : Prop :=
    match a with
    | read va => s = s'
    | write va val =>
        exists ma : madd, va_mapped_to_ma s va ma /\
          memory s' = update (memory s) ma
                        (mk_page (RW (Some val)) (Os (active_os s))) /\
          differ_at_most_memory s s' ma
    | chmod =>
        (trusted_os ctxt s /\
         s' = mk_State (active_os s) svc running (oss s) (hypervisor s) (memory s))
        \/
        (~ trusted_os ctxt s /\
         s' = mk_State (active_os s) usr running (oss s) (hypervisor s) (memory s))
    end.

  (* Ejercicio 7.5
     Formalizar las condiciones (propiedades) iii, v y vi de Valid State
     descriptas en la sección 3.2 de [GBCL11]. *)

  Definition valid_state_iii (s : State) : Prop :=
    (aos_activity s = waiting \/
     (trusted_os ctxt s /\ aos_activity s = running)) ->
    aos_exec_mode s = svc.

  Definition inyective {A B : Set} (pmap : A ⇸ B) :=
    forall (x y : A) (b : B), pmap x = Some b -> pmap y = Some b -> x = y.

  Definition valid_state_v (s : State) : Prop :=
    forall (osi : os_ident) (pmap : padd ⇸ madd),
      hypervisor s osi = Some pmap ->
      (forall (pa : padd) (ma : madd), pmap pa = Some ma ->
         exists pg : page, memory s ma = Some pg /\ page_owned_by pg = Os osi) /\
      inyective pmap.

  Definition valid_state_vi (s : State) : Prop :=
    forall (osi : os_ident) (ma_pt : madd) (pg : page) (va_to_ma : vadd ⇸ madd),
      memory s ma_pt = Some pg ->
      page_owned_by pg = Os osi ->
      page_content pg = PT va_to_ma ->
      forall (va : vadd) (ma : madd), va_to_ma va = Some ma ->
        exists pg' : page, memory s ma = Some pg' /\
          (os_accessible va -> page_owned_by pg' = Os osi) /\
          (~ os_accessible va -> page_owned_by pg' = Hyp).


  Definition valid_state (s : State) : Prop :=
    valid_state_iii s /\ valid_state_v s /\ valid_state_vi s.
  
  (* Ejercicio 7.4
     Definir la relación One-step Execution presentada en la sección 3.3 de
     [GBCL11]. *)

  Inductive one_step : State -> Action -> State -> Prop :=
  | step : forall (s s' : State) (a : Action),
      valid_state s -> Pre s a -> Post s a s' -> one_step s a s'.

  Notation "a ⇒ s ↪ s'" := (one_step s a s') (at level 50).


  (* Ejercicio 7.6
     Probar que la ejecución de las acciones especificadas en el tercer
     ejercicio preservan la validez de la propiedad iii de Valid State. *)

  Theorem one_step_preserves_prop_iii : forall (s s' : State) (a : Action),
      a ⇒ s ↪ s' -> valid_state_iii s'.
  Proof.
    intros s s' a H.
    destruct H as [s s' a Hvalid Hpre Hpost].
    destruct Hvalid as [Hiii _].
    destruct a as [va | va val | ].
    - simpl in Hpost.
      rewrite <- Hpost.
      assumption.
    - simpl in Hpost.
      destruct Hpost as [ma [_ [_ [Hos [Hmode [Hact _]]]]]].
      unfold valid_state_iii, trusted_os in *.
      rewrite Hos, Hmode, Hact.
      assumption.
    - simpl in Hpost.
      destruct Hpost as [[Htrusted Hs'] | [Hnot_trusted Hs']].
      + rewrite Hs'.
        unfold valid_state_iii.
        simpl.
        intros _.
        reflexivity.
      + rewrite Hs'.
        unfold valid_state_iii.
        simpl.
        intros [Hwaiting | [Htrusted _]].
        * discriminate Hwaiting.
        * unfold trusted_os in *.
          simpl in Htrusted.
          contradiction.
  Qed.


  (* Ejercicio 7.7
     Formalizar el lema Read isolation presentado en la sección 4 de [GBCL11]
     y probar su validez.
     Ayuda: En la prueba de este lema pueden ser de utilidad las propiedades v
     y vi de Valid State. *)

  Theorem read_isolation : forall (s s' : State) (va : vadd),
      read va ⇒ s ↪ s' ->
      exists ma : madd, va_mapped_to_ma s va ma /\
        exists pg : page, memory s ma = Some pg /\
          page_owned_by pg = Os (active_os s).
  Proof.
    intros s s' va H.
    inversion H as [s0 s1 a Hvalid Hpre Hpost].
    subst.
    destruct Hvalid as [_ [Hv Hvi]].
    simpl in Hpre.
    destruct Hpre as [Haccessible [_ [ma [Hmapped _]]]].
    exists ma.
    split.
    - assumption.
    - destruct Hmapped as [o [pmap [ma_pt [pg [va_to_ma [Hoss [Hhyp [Hpmap [Hmem [Hpt Hva]]]]]]]]]].
      destruct (Hv (active_os s) pmap Hhyp) as [Hown _].
      destruct (Hown (curr_page o) ma_pt Hpmap) as [pg_pt [Hmem_pt Hown_pt]].
      rewrite Hmem in Hmem_pt.
      injection Hmem_pt as Hpg.
      rewrite <- Hpg in Hown_pt.
      destruct (Hvi (active_os s) ma_pt pg va_to_ma Hmem Hown_pt Hpt va ma Hva)
        as [pg' [Hmem' [Hacc _]]].
      exists pg'.
      split.
      + assumption.
      + apply Hacc.
        assumption.
  Qed.

End Actions.