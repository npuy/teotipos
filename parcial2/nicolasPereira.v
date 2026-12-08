(* Nicolas Pereira - 5.139.786-4 *)

Require Import List.
Require Import Lia. (* uso opcional *)
Require Import Inverse_Image. (* uso opcional *)
Require Import Wf_nat. (* uso opcional *)

From Stdlib Require Import Arith.

Section Ej1.

Inductive list (A:Set): Set :=
  listNil : list A |
  listCons : A -> list A -> list A.

Fixpoint append (A:Set) (a b : list A) : list A :=
  match a with
  | listNil _ => b
  | listCons _ x lr => listCons A x (append A lr b)
  end.

Inductive sorted : list nat -> Prop :=
  sorted0 : sorted (listNil nat) |
  sorted1 : forall n:nat, sorted (listCons nat n (listNil nat)) |
  sortedS : forall (a b:nat) (x:list nat), a > b -> sorted (listCons nat b x)
    -> sorted (listCons nat a (listCons nat b x)).

Inductive noRep : list nat -> Prop :=
  noRep0 : noRep (listNil nat) |
  noRep1 : forall n:nat, noRep (listCons nat n (listNil nat)) |
  noRepS : forall (a b:nat) (x:list nat), ~ a = b -> noRep (listCons nat b x) 
    -> noRep (listCons nat a (listCons nat b x)).

Hint Constructors sorted noRep : core. (* uso opcional *)

(* Lemma Ej11 : forall (l : list nat), sorted l -> noRep l.
Proof.
  induction l; intro H.
  - apply noRep0.
  - inversion H. 
    + apply noRep1.
    + subst.
      apply noRepS;
      try (apply IHl; assumption).
Qed. *)

Lemma Ej12 : forall (x:nat) (l : list nat), sorted (listCons nat x l) -> sorted l.
Proof.
  intros x l H.
  inversion H.
  - apply sorted0.
  - assumption.
Qed.

(* Lemma Ej13: forall (l1 l2:list nat), sorted (append nat l1 l2) -> sorted l1 /\ sorted l2.
Proof.
...
Qed. *)

End Ej1.


Section Ej2.
 
Definition Var := nat.
Definition Valor := nat.

Definition Memoria := Var -> Valor.

Definition lookup (m : Memoria) (v : Var) : Valor := m v.
 
Definition eqVar (v1 v2 : Var) : bool :=
  Nat.eqb v1 v2.
		
Definition update (m : Memoria) (v : Var) (w : Valor) : Memoria :=
  fun v' => if eqVar v v' then w else m v'.
 
Inductive Instr : Set :=
  | iAss : Var -> Valor -> Instr
  | iComp : Instr -> Instr -> Instr
  | iIf : Var -> Var -> Instr -> Instr -> Instr.

Inductive Execute : Memoria -> Instr -> Memoria -> Prop :=
  | xAss : forall (m : Memoria) (v : Var) (w : Valor),
      Execute m (iAss v w) (update m v w)
  | xSeq : forall (m m1 m2 : Memoria) (i ir : Instr),
      Execute m i m1 -> Execute m1 ir m2 -> Execute m (iComp i ir) m2
  | xIfT : forall (m m' : Memoria) (i1 i2 : Instr) (v1 v2 : Var),
      lookup m v1 = lookup m v2 -> Execute m i1 m' -> Execute m (iIf v1 v2 i1 i2) m'
  | xIfF : forall (m m' : Memoria) (i1 i2 : Instr) (v1 v2 : Var),
      ~ (lookup m v1 = lookup m v2) -> Execute m i2 m' -> Execute m (iIf v1 v2 i1 i2) m'.

Lemma Ej2_1: forall (m1 m2:Memoria)(var:Var)(val:Valor),
  Execute m1 (iAss var val) m2 -> lookup m2 var = val.
Proof.
  intros m1 m2 var val H.
  inversion H.
  unfold lookup.
  subst.
  unfold update.
  unfold eqVar.
  rewrite Nat.eqb_refl.
  reflexivity.
Qed.

Lemma Ej2_2: forall (m1 m2:Memoria)(v1 v2:Var) (i1 i2:Instr),
  (lookup m1 v1) <> (lookup m1 v2) -> Execute m1 (iIf v1 v2 i1 i2) m2 -> Execute m1 i2 m2.
Proof.
  intros m1 m2 v1 v2 i1 i2 H1 H2.
  inversion H2; subst.
  - elim H1.
    assumption.
  - assumption.
Qed.

(* Lemma Ej2_3: forall (m1 m2 m3:Memoria)(v1 v2:Var) (val:Valor) (i1 i2:Instr),
  Execute m1 (iComp (iAss v1 val) (iAss v2 val)) m2 -> Execute m2 i1 m3 ->
  Execute m2 (iIf v1 v2 i1 i2) m3.
Proof.
...
Qed. *)

End Ej2.


Section Ej3.

Variable A: Set.

Set Implicit Arguments. (* Puede quitar esta línea si lo prefiere *) 

Inductive tree : Set :=
| leaf : tree 
| node : A -> tree -> tree -> tree.

Fixpoint size (t : tree) {struct t} : nat :=
  match t with
  | leaf => 0
  | node _ tl tr => 1 + size tl + size tr
  end.

Definition tree_lt (t1 t2 : tree) := size t1 < size t2.

Lemma L3 : well_founded tree_lt.
Proof.
  unfold tree_lt.
  apply wf_inverse_image.
  apply lt_wf.
Qed.

End Ej3.