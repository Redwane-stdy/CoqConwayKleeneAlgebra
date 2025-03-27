(* La définition suis exactement la definition présente dans la 
page wikipedia semiring *)

Class Mult_Monoid (A : Type) (dot : A -> A -> A) (one : A) := {
  mult_assoc : forall x y z : A, dot x (dot y z) = dot (dot x y) z;
  one_left : forall x : A, dot one x = x;
  one_right : forall x : A, dot x one = x
}.

Class Plus_Monoid (A : Type) (dot : A -> A -> A) (zero : A) := {
  plus_comm : forall x y : A, dot x y = dot y x;
  plus_assoc : forall x y z : A, dot x (dot y z) = dot (dot x y) z;
  zero_left : forall x : A, dot zero x = x;
  zero_right : forall x : A, dot x zero = x
}.



Class SemiRing (A : Type)
               (mult : A -> A -> A) (one : A) 
               (plus : A -> A -> A) (zero : A)
               (multmonoid : Mult_Monoid A mult one) 
               (plusmonoid : Plus_Monoid A plus zero) := {

  left_distrib : forall x y z : A, mult x (plus y z) = plus (mult x y) (mult x z);
  right_distrib : forall x y z : A, mult (plus x y) z = plus (mult x z) (mult y z);
  
  zero_mul : forall x : A, mult zero x = zero;
  mul_zero : forall x : A, mult x zero = zero
}.

(* Remarque, on devrait pouvoir utiliser la syntaxe : subclass '(class) pour recuperer
tout les champs au lieu de les repasser en parametre a chaque fois,
mais j'ai du mal avec la syntaxe donc je garde ca pour l'instant. *)

Class StarSemiRing 
  (A : Type) 
  (mult : A -> A -> A) (one : A) 
  (plus : A -> A -> A) (zero : A) 
  (star : A -> A)
  (multmonoid : Mult_Monoid A mult one)
  (plusmonoid : Plus_Monoid A plus zero)
  (semiring : SemiRing A mult one plus zero multmonoid plusmonoid) := {
  
  (* Star Unrolling *)
  star_unroll : forall x : A, plus one (mult x (star x)) = star x;
  
  (* Star Absorption *)
  star_absorb : forall x : A, mult (star x) x = mult x (star x)
}.


Require Import Bool.


Fixpoint bool_star (x : bool) : bool :=
  match x with
  | false => true
  | true => true   
  end.

Instance BoolMultMonoid : Mult_Monoid bool andb true.
Proof.
 split.
  - intros x y z. apply Bool.andb_assoc.
  - intros x. apply Bool.andb_true_l.
  - intros x. apply Bool.andb_true_r.
Qed.

Instance BoolPlusMonoid : Plus_Monoid bool orb false.
Proof.
  split.
  - intros x y. apply Bool.orb_comm.
  - intros x y z. apply Bool.orb_assoc.
  - intros x. apply Bool.orb_false_l.
  - intros x. apply Bool.orb_false_r.
Qed.

Lemma andb_orb_distribute_l : forall x y z : bool,
  andb x (orb y z) = orb (andb x y) (andb x z).
Proof.
  intros x y z.
  destruct x, y, z; simpl; try reflexivity.
Qed.

Lemma andb_orb_distribute_r : forall x y z : bool,
  andb (orb x y) z = orb (andb x z) (andb y z).
Proof.
  intros x y z.
  destruct x, y, z; simpl; try reflexivity.
Qed.

Instance BoolSemiRing : SemiRing bool andb true orb false BoolMultMonoid BoolPlusMonoid.
Proof.
  split.
  - intros x y z. apply andb_orb_distribute_l.
  - intros x y z. apply andb_orb_distribute_r.
  - intros x. apply Bool.andb_false_l.
  - intros x. apply Bool.andb_false_r.
Qed.

Instance BoolStarSemiRing : StarSemiRing bool andb true orb false bool_star BoolMultMonoid BoolPlusMonoid BoolSemiRing.
Proof.
  split.
  - intros x. simpl. destruct x. reflexivity. reflexivity.  (* Proof of star_unroll *)
  - intros x. simpl. destruct x. reflexivity. reflexivity.  (* Proof of star_absorb *)
Qed.
























