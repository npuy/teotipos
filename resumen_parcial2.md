# Resumen – Segundo Parcial de Teoría de Tipos (Prácticos 4, 5 y 6)

> Temas: **tipos inductivos y recursión** (P4), **inversión** (P5), **especificación, extracción y verificación de programas funcionales** (P6).
> Diapositivas relacionadas: `05 - Inducción y Recursión`, `06 - Inversión`, `07 - Verificación de programas funcionales`.

---

## 0. Qué esperar (por el formato del Parcial 1)

El primer parcial tuvo 5 problemas, todos para resolver en Rocq/Coq, con la consigna **"sin usar tácticas automáticas ni lógica clásica"** y un problema de **definir tipos** (el de `ArbNat`). Es razonable esperar lo mismo ahora, por ejemplo:

1. **Definir** un tipo inductivo (paramétrico, una familia indexada o mutuo) y/o un **predicado inductivo** (relación).
2. **Definir una función** recursiva (`Fixpoint`) sobre ese tipo.
3. **Probar por inducción** una propiedad de la función (muchas veces hace falta un lema auxiliar).
4. **Probar con `inversion`** un caso imposible o una propiedad de una relación (transitividad, determinismo, etc.).
5. **Especificar** un programa con `{x | P x}` o `{A}+{B}`, probarlo y extraerlo, o probar que una relación es **bien fundada**.

Salvo que la letra lo permita, **no uses `auto`, `lia`, `tauto` ni `intuition`**. Practicá las pruebas a mano.

---

## 1. Tipos inductivos (Práctico 4)

### 1.1 Las variantes

| Tipo | Ejemplo | Nota |
|---|---|---|
| Simple | `nat`, `bool` | |
| **Paramétrico** | `list (A:Set)`, `bintree (A:Set)` | El parámetro es **fijo y global** en todos los constructores |
| **Familia indexada** | `Array (A:Set) : nat -> Set` | El índice **varía** entre constructores |
| **Mutuo** | `Gtree` / `forest`, `Instr` / `LInstr` | `Inductive ... with ...` |
| **Predicado inductivo** | `leq`, `Even`, `sorted`, `mirror` | Vive en `Prop` |

Las definiciones de tus prácticos que conviene saber escribir de memoria:

```coq
Inductive list (A:Set) : Set :=
  | listNil  : list A
  | listCons : A -> list A -> list A.

Inductive bintree (A:Set) : Set :=
  | bintreeNil  : bintree A
  | bintreeCons : A -> bintree A -> bintree A -> bintree A.

(* Familia indexada: el largo va en el tipo *)
Inductive Array (A:Set) : nat -> Set :=
  | empty : Array A 0
  | add   : forall n:nat, A -> Array A n -> Array A (S n).

Inductive Matrix (A:Set) : nat -> nat -> Set :=
  | one_col : forall n:nat, Array A n -> Matrix A 1 n
  | add_col : forall n m:nat, Matrix A m n -> Array A n -> Matrix A (S m) n.

(* Mutuo: árboles generales, nodos internos de tipo A y hojas de tipo B *)
Inductive Gtree (A B:Set) : Set :=
  | leaf : B -> Gtree A B
  | node : A -> forest A B -> Gtree A B
with forest (A B:Set) : Set :=
  | empty_f  : forest A B
  | add_tree : Gtree A B -> forest A B -> forest A B.

(* Árbol completo de altura n (4.20) *)
Inductive ACom (A:Set) : nat -> Set :=
  | AComNil  : A -> ACom A 0
  | AComCons : forall n, A -> ACom A n -> ACom A n -> ACom A (S n).
```

### 1.2 Predicados / relaciones inductivas

Cada constructor es una **regla de inferencia**: primero las premisas, y la conclusión es el predicado aplicado.

```coq
Inductive leq : nat -> nat -> Prop :=
  | leq0 : forall n, leq 0 n
  | leqS : forall n m, leq n m -> leq (S n) (S m).

Inductive sorted (A:Set) (R:A->A->Prop) : list A -> Prop :=
  | sorted0 : sorted A R (listNil A)
  | sorted1 : forall a, sorted A R (listCons A a (listNil A))
  | sortedS : forall a b x, R a b -> sorted A R (listCons A b x)
                -> sorted A R (listCons A a (listCons A b x)).

Inductive mirror (A:Set) : bintree A -> bintree A -> Prop :=
  | mirror0 : mirror A (bintreeNil A) (bintreeNil A)
  | mirrorS : forall a x1 x2 y1 y2, mirror A x1 y2 -> mirror A x2 y1 ->
              mirror A (bintreeCons A a x1 x2) (bintreeCons A a y1 y2).

Inductive isomorfo (A:Set) : bintree A -> bintree A -> Prop :=
  | isomorfo0 : isomorfo A (bintreeNil A) (bintreeNil A)
  | isomorfoS : forall a b x y z t, isomorfo A x y -> isomorfo A z t ->
                isomorfo A (bintreeCons A a x z) (bintreeCons A b y t).

(* l1 es posfijo de l2 *)
Inductive posfijo (A:Set) : list A -> list A -> Prop :=
  | posfijo0 : forall l, posfijo A l l
  | posfijo1 : forall a l m, posfijo A l m -> posfijo A l (listCons A a m).

(* Pertenencia: "acá" o "más adelante" *)
Inductive Mem (A:Set) (a:A) : list A -> Prop :=
  | here  : forall x, Mem A a (cons a x)
  | there : forall x, Mem A a x -> forall b, Mem A a (cons b x).
```

**Patrón "pertenece / sin repetidos"** (5.3 y 5.4):

```coq
Inductive isSet : List -> Prop :=
  | nullSet : isSet nullL
  | consSet : forall a l, isSet l -> ~ MemL a l -> isSet (consL a l).

Inductive Pertenece : A -> AB -> Prop :=
  | hereAB      : forall a l r, Pertenece a (cons a l r)
  | thereLeftAB : forall a b l r, Pertenece a l -> Pertenece a (cons b l r)
  | thereRigthAB: forall a b l r, Pertenece a r -> Pertenece a (cons b l r).
```

**Semántica operacional como relación** (5.5 y 5.7): cada regla del enunciado es un constructor.

```coq
Inductive BEval : BoolExpr -> Memoria -> Valor -> Prop :=
  | evar   : forall v m, BEval (bvar v) m (lookup m v)
  | eandl  : forall e1 e2 m, BEval e1 m false -> BEval (band e1 e2) m false
  | eandrl : forall e1 e2 m, BEval e1 m true -> BEval e2 m true -> BEval (band e1 e2) m true
  ...
(* Execute y ExecuteList son mutuamente inductivos, porque Begin..End contiene una LInstr *)
Inductive Execute : Instr -> Memoria -> Memoria -> Prop := ...
with ExecuteList : LInstr -> Memoria -> Memoria -> Prop := ...
```

### 1.3 Qué significa una definición inductiva (pregunta teórica típica)

Al escribir `Inductive nat := O | S : nat -> nat` decimos tres cosas:
1. **Construcción.** Los objetos se construyen con los constructores.
2. **Unicidad.** Es la *única* forma de construirlos, lo que da **inducción y análisis de casos**.
3. **Distinción.** Constructores distintos dan objetos distintos (**`discriminate`**) y los constructores son inyectivos (**`injection`**).

Otros conceptos:
- **Elementos canónicos** (`0`, `S 0`) frente a **no canónicos** (`pred 0`, `1+1`), que significan algo solo si reducen a uno canónico.
- **Reducción ι (iota)**: un destructor (`match`) aplicado a un término con forma de constructor reduce. Ejemplo: `pred (S (S 0)) →δ (fun n => match …) (S (S 0)) →β match (S (S 0)) with … →ι S 0`.
- **Destructores generados**: `I_ind` (eliminación hacia `Prop`, para pruebas), `I_rec` (hacia `Set`, para programas) e `I_rect` (hacia `Type`).

```text
nat_ind : forall P:nat->Prop, P 0 -> (forall n, P n -> P (S n)) -> forall n, P n
Even_ind: forall P:nat->Prop, P 0 -> (forall n, Even n -> P n -> P (S (S n))) -> forall n, Even n -> P n
array_ind: forall A (P: forall n, array A n -> Prop),
  P 0 (empty A) -> (forall n a x, P n x -> P (S n) (add A n a x)) -> forall n v, P n v
```

`elim x` equivale a `apply I_ind` (o `I_rec` si el goal está en `Set`).

- Los **conectivos** también son inductivos: `and` (`conj`), `or` (`or_introl`/`or_intror`), `False` (sin constructores, así que `False_ind : False -> P`), `True` (`I`), `eq` (`eq_refl`) y `ex` (`ex_intro`).

---

## 2. Funciones: `match` y `Fixpoint`

- La recursión tiene que ser **estructural**: cada llamada recursiva va sobre un subtérmino **estructuralmente menor** del argumento decreciente (`{struct x}`).
- Para recursión mutua se usa `Fixpoint f ... with g ...`.

```coq
Fixpoint sum (n m:nat) {struct n} : nat :=
  match n with O => m | S k => S (sum k m) end.

Fixpoint prod (n m:nat) : nat :=
  match n with O => O | S k => sum m (prod k m) end.

Fixpoint leBool (n m:nat) : bool :=
  match n, m with
  | O, _ => true | S _, O => false | S k, S p => leBool k p end.

(* Reverse con acumulador: OJO, las pruebas necesitan un lema generalizado sobre el acumulador *)
Fixpoint reverseAux (A:Set) (l ret:list A) : list A :=
  match l with listNil _ => ret | listCons _ x lr => reverseAux A lr (listCons A x ret) end.

Fixpoint filter (A:Set) (f:A->bool) (l:list A) : list A :=
  match l with
  | listNil _ => listNil A
  | listCons _ x lr => if f x then listCons A x (filter A f lr) else filter A f lr
  end.

Fixpoint insert (n:nat) (l:listN) : listN :=
  match l with
  | listNil _ => listCons nat n (listNil nat)
  | listCons _ m l1 => if leBool n m then listCons nat n l else listCons nat m (insert n l1)
  end.
Fixpoint insert_sort (l:listN) : listN :=
  match l with listNil _ => listNil nat | listCons _ n l1 => insert n (insert_sort l1) end.

(* Recursión mutua *)
Fixpoint countExt (A B:Set) (t:Gtree A B) : nat :=
  match t with leaf _ _ _ => 1 | node _ _ _ f => countExtF A B f end
with countExtF (A B:Set) (f:forest A B) : nat :=
  match f with empty_f _ _ => 0 | add_tree _ _ t1 f1 => countExt A B t1 + countExtF A B f1 end.

(* Sobre una familia: el índice aparece en el patrón *)
Fixpoint h (A:Set) (n:nat) (t:ACom A n) : nat :=
  match t with AComNil _ _ => 1 | AComCons _ m _ l r => h A m l + h A m r end.

(* Memoria como función *)
Definition update (m:Memoria) (v:Var) (w:Valor) : Memoria :=
  fun v' => if Nat.eqb v v' then w else m v'.
```

> **Ojo con los argumentos implícitos.** Fuera de una `Section` los constructores llevan el parámetro explícito (`listCons A x l`). En el `match` se escribe con `_`: `listCons _ x lr`. Con la `list` de la stdlib se usa `@cons A a x` o simplemente `cons a x`.

---

## 3. Tácticas clave

| Táctica | Para qué |
|---|---|
| `destruct x` / `case x` | Análisis de casos **sin** hipótesis inductiva |
| `destruct (f x) eqn:E` | Casos sobre el resultado de una expresión, guardando `E : f x = true` (alternativa vieja: `case_eq`) |
| `induction x as [| a l IH]` | Inducción (hace `intros` y después `elim`) |
| `induction H` | Inducción **sobre la prueba** de un predicado inductivo |
| `elim x` | `apply` del principio de inducción, sin `intros` |
| `simpl` / `unfold f` | Reducir o desplegar |
| `rewrite H`, `rewrite <- H`, `rewrite H in H'` | Reescribir |
| `reflexivity`, `symmetry` | Igualdad |
| `discriminate` / `discriminate H` | Cierra el goal si hay `c1 ... = c2 ...` con constructores distintos |
| `injection H` | De `S n = S m` saca `n = m` |
| `simplify_eq` | `discriminate` o `injection`, según corresponda |
| `constructor` / `apply c` / `constructor i` | Aplicar un constructor |
| `inversion H` / `inversion_clear H` | Ver §4 |
| `subst` | Elimina variables usando igualdades `x = t` |
| `revert x H` / `generalize dependent x` | **Generalizar antes de la inducción**, para tener una HI más fuerte |
| `apply (lema a b)` / `apply lema with (x:=t)` | Instanciar a mano |
| `contradiction` | Cuando hay `H : P` y `H' : ~P`, o `False` |
| `exists t` | Introducir un testigo en `ex` o en `sig` |
| `left` / `right` | Para `\/` y también para `{A}+{B}` |
| `functional induction (f x)` | Inducción siguiendo la definición de `f` (requiere `FunInd`) |

---

## 4. Inversión (Práctico 5 y diapositiva 06)

### 4.1 La idea

Un predicado inductivo `I u` solo pudo construirse con alguno de sus constructores **cuyo índice unifica con `u`**. Por eso:

```text
Even x  <->  x = 0  \/  exists y, x = S (S y) /\ Even y
```

y de ahí sale `Even (S 0) -> False`.

**Principio de inversión** (generación automática). Para cada constructor `ci : (y⃗ : T⃗) -> I t⃗i`:

```text
I u⃗ -> ∨_i ∃ y⃗. (u⃗ = t⃗i)
```

Después se simplifican las igualdades con `discriminate`/`injection` y los casos que no unifican **desaparecen**.

### 4.2 Las tácticas

- `inversion H`: genera un subgoal por cada constructor posible, con los argumentos del constructor y las igualdades que hacen falta en el contexto.
- `inversion_clear H`: lo mismo, pero borra `H` y las igualdades ya usadas.
- `Derive Inversion nombre with (forall ..., I ...)` y después `inversion H using nombre`: genera el lema de inversión una sola vez y lo reusa.
- Casi siempre conviene `inversion H; subst.`

### 4.3 Recetas

**(a) Caso imposible, cerrar con `inversion`.** Si ningún constructor encaja, el goal se cierra solo.

```coq
Theorem not_sn_le_o : forall n, ~ LE (S n) 0.
Proof. intros n H. inversion H. Qed.

Theorem nil_empty : forall A (a:A), ~ Mem A a nil.
Proof. intros A a H. inversion H. Qed.

Theorem isomorfo_vacio : forall A a l r, ~ isomorfo A (bintreeNil A) (bintreeCons A a l r).
Proof. intros. intro H. inversion H. Qed.
```

**(b) Inversión encadenada sobre un número concreto.**

```coq
Theorem not_4_LE_3 : ~ LE 4 3.
Proof.
  intro H.
  inversion_clear H as [| x y H1].
  inversion_clear H1 as [| x y H2].
  inversion_clear H2 as [| x y H3].
  inversion_clear H3.
Qed.
```

**(c) Sacar información de los sub-términos.**

```coq
Theorem isomorfo_subarboles : forall A a1 a2 l1 r1 l2 r2,
  isomorfo A (bintreeCons A a1 l1 r1) (bintreeCons A a2 l2 r2) ->
  isomorfo A l1 l2 /\ isomorfo A r1 r2.
Proof. intros. inversion H; split; assumption. Qed.
```

**(d) Inducción en una relación más inversión en la otra (transitividad).** Es **el patrón más importante del práctico**: hacer `revert` del tercer elemento antes de la inducción.

```coq
Theorem trans_le : forall a b c, LE a b /\ LE b c -> LE a c.
Proof.
  intros a b c [H1 H2]. revert c H2.
  induction H1 as [n | n m H IH]; intros c H2.
  - apply Le_O.
  - inversion H2; subst. apply Le_S. apply IH. assumption.
Qed.
```

`isomorfo_transitiva` es idéntica: `revert tc H2`, `induction H1`, `inversion H2; subst`, `apply isomorfoS` y se usan las HI.

**(e) Determinismo de una semántica** (`BEval e m w1 -> BEval e m w2 -> w1 = w2`):

```coq
intros m e w1 w2 [H1 H2]. revert w2 H2.
induction H1; intros w2 H2; inversion H2; subst; try reflexivity.
(* los casos que quedan se cierran con la HI: apply IHBEval; assumption *)
```

**(f) Inversión sobre una semántica de instrucciones** (Execute). Se hace una inversión por cada capa del programa:

```coq
Theorem teo_7_3 : forall p m m', Execute (Iwhile (bbool false) p) m m' -> m = m'.
Proof.
  intros p m m' H. inversion H; subst.
  - inversion H2.      (* xWhileTrue: necesitaría BEval (bbool false) m true, imposible *)
  - reflexivity.       (* xWhileFalse *)
Qed.
```

Para `(If ¬c Then e1 Else e2)` sale `inversion H` y en cada rama `inversion` sobre el `BEval (bnot c) ...` para obtener `BEval c ...` con el valor opuesto.

Para programas con `Begin ... End` (PP, swap) se encadena así: `inversion` del `Iprog`, después del `ExecuteList` (`xNext`), del `Execute` de cada asignación (`xAss`) y del `BEval` de la expresión. Al final se usan los lemas `lookup (update m v w) v = w` y `v <> v' -> lookup (update m v w) v' = lookup m v'`.

**(g) Funciones con `if` y propiedades de "no pertenece".**

```coq
Lemma DeleteAllNotMember : forall l x, ~ MemL x (deleteAll x l).
Proof.
  intros l x H. induction l.
  - inversion H.
  - simpl in H. destruct (equal x a) eqn:E.
    + contradiction.                         (* HI: ~ MemL x (deleteAll x l) *)
    + inversion H; subst.
      * apply (equal2 a). assumption.        (* x = a pero equal a a = false *)
      * contradiction.
Qed.
```

---

## 5. Recetas de inducción (Práctico 4)

1. **Inducir sobre el argumento en el que recursa la función.** Como `sum` recursa en `n`, inducción en `n`.
2. Patrón base: `induction l as [| a r HI]; simpl; [reflexivity | rewrite HI; reflexivity]`. Así salen L1, L4, L7, L10, `FusionFilterMap`, etc.
3. **Si aparece un `if`/`match` sobre `P a`:** `destruct (P a) eqn:Ha`. En L9 hace falta `eqn` para reescribir `P a = true` después del segundo `filter`.
4. **Lemas auxiliares** cuando la HI no alcanza:
   - `SumConm` necesita `SumO` (n+0=n) y `SumS` (n+S m = S n + m).
   - `ProdConm` necesita `prod n 0 = 0` y `prod n (S m) = sum n (prod n m)`.
   - `ProdAsoc` necesita distributividad a derecha: `prod (sum n m) p = sum (prod n p) (prod m p)`.
   - `length (reverse l) = length l` con acumulador: **generalizar** a `forall acc, length (reverseAux l acc) = length l + length acc` (con `intro acc` después de la inducción).
5. **Familias indexadas**: `induction t` sobre `t : ACom A n` también introduce el índice. Ejemplo `h_2n`:
   ```coq
   induction t as [| n a l IHl r IHr].
   - reflexivity.
   - rewrite potS. simpl. rewrite IHl, IHr. reflexivity.
   ```
6. **Inducción sobre la prueba de una relación** cuando la hipótesis es inductiva (`posfijo A l1 l2 -> exists l3, l2 = l3 ++ l1` se hace con `induction H`).
7. **Relación generada por función**: para `mirror A t (inverse A t)` se hace inducción en `t` y `apply mirrorS; assumption`.
8. Bool con 2 o 3 variables: `destruct a; destruct b; reflexivity` (o `simpl; intro h; discriminate h` para los `<->`).

---

## 6. Especificación, extracción y verificación (Práctico 6)

### 6.1 Especificación de un programa

```text
∀ i ∈ Input. ψ(i) → ∃ o ∈ Output. φ(i, o)
```

En Coq se escribe con **existenciales con contenido computacional** (viven en `Set`):

| Notación | Tipo | Se extrae |
|---|---|---|
| `{x : A | P x}` | `sig` (Set) | **sí**, el testigo `x` |
| `{x : A | P x & Q x}` | `sig2` | sí |
| `{x : A & P x}` | `sigS` / `sigT` (P : A → Set) | sí |
| `{A} + {B}` | `sumbool` (A B : Prop) | **sí**, como un *booleano* |
| `A + {B}` | `sumor` | sí, como `option`-ish |
| `exists x, P x` | `ex` (Prop) | **no** (se borra) |
| `A \/ B` | `or` (Prop) | no |

- **Información computacional** es la que vive en `Set`; **información lógica** es la que vive en `Prop`.
- La **extracción** recorre el término de prueba, conserva lo que está en `Set`, olvida lo que está en `Prop` y mantiene la estructura.
- Para que `p : ∀i, ψ i → {o | φ i o}` dé una función `Input → Output`, hace falta `Input, Output : Set` y `ψ, φ : Prop`.

> ⚠️ **Restricción de eliminación**: no se puede hacer `destruct`/`elim` de una hipótesis en `Prop` (por ejemplo un `exists` o un `\/`) cuando el goal está en `Set` (`{x | ...}`, `{A}+{B}`). Hay que usar hipótesis en `Set` (`sig`, `sumbool`) o funciones booleanas.

> Terminá las pruebas que vas a extraer o computar con **`Defined.`** en vez de `Qed.`, así quedan transparentes.

### 6.2 Comandos de extracción

```coq
Require Extraction.
Extraction Language Haskell.
Require Import Coq.extraction.ExtrHaskellBasic.  (* mapea bool, option, list... a los tipos de Haskell *)
Extraction "predecesor" predspec.                (* a un archivo *)
Extraction predspec. Recursive Extraction f.     (* a pantalla *)
Extract Inductive bool => "Bool" ["True" "False"].
Extract Constant idcoq => "idhaskell".
```

### 6.3 Síntesis: el programa sale de la prueba

```coq
Lemma predspec : forall n:nat, {m:nat | n = 0 /\ m = 0 \/ n = S m}.
Proof.
  destruct n.
  - exists 0. left. split; reflexivity.
  - exists n. right. reflexivity.
Defined.
```

La extracción produce `predspec n = case n of O -> O; S n' -> n'`.

**División euclídea** (6.6). La estructura de la prueba **es** el algoritmo:

```coq
Definition nat_div_mod :
  forall a b:nat, b <> 0 -> {qr:nat*nat | spec_res_nat_div_mod a b qr}.
Proof.
  intros a b H. induction a.
  - exists (0,0). simpl. lia.
  - destruct IHa as [[q r] H1]. simpl in H1.
    destruct (lt_dec r (b-1)).          (* lt_dec : {r < b-1} + {~ r < b-1}, en Set *)
    + exists (q, r+1). simpl. lia.
    + exists (q+1, 0). simpl. lia.
Defined.
```

**Árbol espejo por síntesis** (6.2.1): inducción en `t`, se destruyen las dos HI (son `sig`) con `elim IHt1` / `elim IHt2` y se arma el testigo `exists (bintreeCons A a t2' t1')`.

### 6.4 Verificación: se da el programa y se prueba que cumple

La verificación es el proceso inverso de la síntesis: se tiene el programa y la especificación y hay que probar que el programa la cumple. Eso incluye **justificar la terminación** y **probar la especificación**.

Patrón:

```coq
Require Import FunInd.
Functional Scheme beval1_ind := Induction for beval1 Sort Prop.

Lemma beval1C : forall e, {b:Value | BEval e b}.
Proof.
  intro e. exists (beval1 e).          (* el testigo ES el programa *)
  functional induction (beval1 e).     (* un caso por rama del match/if, con las ecuaciones *)
  - apply ebool.
  - rewrite e3 in *; rewrite e4 in *. apply eandrl; assumption.
  ...
Defined.
```

- `functional induction` genera un caso **por cada rama** de la función, con las HI de las llamadas recursivas y ecuaciones `eN : beval1 e1 = true`. Los nombres (`e2`, `e3`, ...) los pone Coq; mirá el contexto antes de usarlos.
- Con `Hint Constructors BEval : core.` muchos casos se cierran con `auto`, pero solo si la letra permite automatización.
- `exists (inverse A t)` y después `functional induction (inverse A t)`, `apply mirror0` y `apply mirrorS; assumption`.
- `reverse` como permutación: `exists (reverse l)`, `functional induction`, y en el caso `cons` se usa `perm_trans` con `perm_cons` y `perm_app`.

**Decidibilidad con `sumbool`** (6.5):

```coq
Functional Scheme leBool_ind := Induction for leBool Sort Prop.
Lemma Le_Gt_dec : forall n m, {Le n m} + {Gt n m}.
Proof.
  intros n m. functional induction (leBool n m).
  - left. apply leO.
  - right. apply gtO.
  - destruct IHb.                      (* la HI es un sumbool, en Set, así que se puede destruct *)
    + left. apply leS. assumption.
    + right. apply gtS. assumption.
Defined.
```

Se extrae como una función `nat -> nat -> bool`.

### 6.5 Terminación: relaciones bien fundadas

- Si el programa es recursivo hay que mostrar que **las llamadas decrecen** según un orden `R` y que `R` es **bien fundado** (no tiene cadenas descendentes infinitas).
- **Accesibilidad:**
  ```coq
  Inductive Acc (A:Set) (R:A->A->Prop) : A -> Prop :=
    Acc_intro : forall x, (forall y, R y x -> Acc R y) -> Acc R x.
  Definition well_founded R := forall a, Acc R a.
  ```
  Intuición: `x` es accesible si ningún camino `R`-descendente desde `x` es infinito.
- `Acc_inv H HRyx : Acc R y` es **estructuralmente menor** que `H : Acc R x`, y por eso se puede recursar sobre la prueba de accesibilidad (`Fix_F`, `well_founded_induction`).

**Receta para probar buena fundación de una relación "subtérmino"** (6.7):

```coq
Theorem well_founded_tree_sub : forall A:Set, well_founded (tree_sub A).
Proof.
  intros A t. induction t.
  - constructor. intros t' H. inversion H.            (* leaf no tiene subárboles *)
  - constructor. intros t' H. inversion H; subst; assumption.  (* t' es t1 o t2, y usamos las HI *)
Defined.
```

**Operadores de buena fundación** (pregunta teórica):
- **Subrelación**: si `R` es b.f. y `R' ⊆ R`, `R'` es b.f.
- **Imagen inversa**: si `R` es b.f. en `B` y `f : A → B`, entonces `x R* y ⟺ f x R f y` es b.f. en `A`.
- **Clausura transitiva** `R+`, **suma disjunta** y **producto lexicográfico** `(a,b) < (a',b') ⟺ a <_A a' ∨ (a = a' ∧ b <_B b')`.
- El caso base típico es `<` en `nat` (`lt_wf`, en `Wf_nat`).

**Orden por tamaño** (6.8) con imagen inversa:

```coq
Require Import Wf_nat Inverse_Image.
Fixpoint size (e:BoolExpr) : nat := match e with
  | bbool _ => 1 | band a b => size a + size b + 1 | bnot a => size a + 1 end.
Definition elt (e1 e2 : BoolExpr) := size e1 < size e2.
Theorem wf_elt : well_founded elt.
Proof. unfold elt. apply wf_inverse_image. apply lt_wf. Defined.
```

---

## 7. Errores frecuentes y detalles de versión

- **Generalizar antes de inducir** (`revert` / `generalize dependent`). Si la HI queda con un valor fijo que no sirve, este es el problema.
- `induction` sobre una hipótesis cuyos índices no son variables (por ejemplo `H : LE (S n) m`) **pierde información**. En ese caso conviene `inversion`, o hacer la inducción sobre otra cosa.
- `inversion` suele dejar igualdades y variables con nombres raros (`H5`, `m0`). Hacé `subst` y mirá el contexto antes de seguir.
- En Coq/Rocq moderno:
  - `Hint Constructors X : core.` necesita la base `: core`.
  - `omega` fue reemplazado por **`lia`** (`Require Import Lia`).
  - `From Stdlib Require Import Arith.` es la forma nueva de Rocq; `Require Import Arith` también funciona.
  - Para usar `functional induction` hay que hacer `Require Import FunInd` y declarar `Functional Scheme f_ind := Induction for f Sort Prop.` (o definir la función con `Function`).
- Dentro de una `Section` con `Variable A : Set`, los constructores **no** llevan `A`; fuera de la sección sí.
- `Nat.eqb_refl`, `Nat.eqb_neq` y `lt_dec` son lemas de la stdlib que se usan para `update`/`lookup` y para la división.

---

## 8. Ejercicios para practicar

Estos ejercicios **no están resueltos en tus archivos** y tienen el estilo del parcial:

| Ejercicio | Qué practica | Pista |
|---|---|---|
| **4.15.2** isomorfo reflexiva y simétrica | inducción en el árbol / en la prueba | Reflexiva: `induction t; constructor; assumption`. Simétrica: `induction H; constructor; assumption` |
| **4.16** `Tree` con info solo en hojas, `mapTree`, contar hojas, `hojas` | definir el tipo, función, inducción con lema `length (append ..)` | `Inductive Tree (A:Set) := hoja : A -> Tree A \| nodo : Tree A -> Tree A -> Tree A`. Para `hojas` usá L4 |
| **4.18** `ABin A B`, #externos = #internos + 1 | dos funciones y una inducción | La HI de los dos hijos más asociatividad/conmutatividad de `+` (o `lia` si se permite) |
| **4.19** `isSubTree` reflexiva y transitiva | predicado inductivo e inducción sobre la prueba | Constructores: `refl : isSubTree t t`, `izq : isSubTree t l -> isSubTree t (consT a l r)` y `der` simétrico. Para la transitividad, inducción sobre la **segunda** hipótesis |
| **6.9** `insert_sort` cumple `sorted le s /\ perm l s` | verificación más compleja | Lemas: `sorted l -> sorted (insert n l)` y `perm (cons n l) (insert n l)`, ambos por inducción en `l` con `destruct (leBool n m) eqn:E` |

Otros ejercicios para inventarse (como en el parcial 1):
- Definir `Even`/`Odd` mutuos y probar `~ Even 1` con `inversion`.
- Probar `forall n, Even n -> Even (n+2)` y `Even (S (S n)) -> Even n` (inversión).
- Probar `Mem a l1 -> Mem a (l1 ++ l2)` y `Mem a l2 -> Mem a (l1 ++ l2)`.
- Especificar `{l' | length l' = length l}` para `map` y extraerlo.
- Probar `{n = m} + {n <> m}` para `nat` (`eq_nat_dec`) por inducción doble, **sin `decide equality`**.

---

## 9. Checklist rápido antes del parcial

- [ ] ¿Sé escribir `Inductive` para un tipo paramétrico, una familia indexada, un tipo mutuo y un predicado?
- [ ] ¿Sé la diferencia entre **parámetro** e **índice**?
- [ ] ¿Sé escribir el principio de inducción `I_ind` de un tipo dado?
- [ ] ¿Sé usar `destruct (f x) eqn:E` cuando hay `if`/`match`?
- [ ] ¿Sé cuándo hacer `revert` antes de `induction`?
- [ ] ¿Sé cerrar casos imposibles con `inversion` o `discriminate`?
- [ ] ¿Sé encadenar `inversion; subst` sobre una semántica (`BEval`, `Execute`)?
- [ ] ¿Sé la diferencia `{x | P x}` / `exists x, P x` y `{A}+{B}` / `A \/ B`, y qué se extrae de cada uno?
- [ ] ¿Sé el patrón de verificación `exists (f x). functional induction (f x).`?
- [ ] ¿Sé definir `Acc` / `well_founded` y probar que una relación de subtérmino es b.f.?
- [ ] ¿Sé usar `wf_inverse_image` + `lt_wf`?
