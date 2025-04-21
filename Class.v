Require Import Setoid.


Generalizable Variables A B mul one add zero star A_inf add_inf zero_inf mul_scal omega.


(* La définition suis exactement la definition présente dans la 
page wikipedia semiring *)

(* Notation *)
Class monoid_addition (A:Type) := monoid_add : A->A->A.
Delimit Scope M_scope with M.
Notation "x + y" := (monoid_add x y) (at level 50, left associativity): M_scope.
Class monoid_multiplication (A:Type) := monoid_mul : A->A->A.
Notation "x × y" := (monoid_mul x y) (at level 40, left associativity): M_scope.
Open Scope M_scope.

Class Plus_Monoid (A : Type) (dot_plus : monoid_addition A) (zero : A) := {
  plus_comm : forall x y : A, x + y = y + x;
  plus_assoc : forall x y z : A, x + (y + z) = (x + y) + z;
  zero_left : forall x : A, zero + x = x;
  zero_right : forall x : A, x + zero = x
}.

Print Plus_Monoid.

Class Mult_Monoid (A : Type) (dot_mult : monoid_multiplication A) (one : A) := {
  mult_assoc : forall x y z : A, x × (y × z) = (x × y) × z;
  one_left : forall x : A, one × x = x;
  one_right : forall x : A, x × one = x
}.


Class SemiRing (A: Type) `(Plus_Monoid A zero) `(Mult_Monoid A one) := {
  left_distrib : forall x y z : A, x × (y + z) = (x × y) + (x × z);
  right_distrib : forall x y z : A, (x  + y) × z = (x × z) + (y × z);
  
  zero_mul : forall x : A, zero × x = zero;
  mul_zero : forall x : A, x × zero = zero
}.

(* Remarque, on devrait pouvoir utiliser la syntaxe : subclass '(class) pour recuperer
tout les champs au lieu de les repasser en parametre a chaque fois,
mais j'ai du mal avec la syntaxe donc je garde ca pour l'instant. *)

Class ConwaySemiRing `(SR:SemiRing A zero one ) (star : A -> A) := {
  
  (* Sum-star-equation (a + b)* = (a* b)* a* *)
  sum_star : forall a b : A, star (a + b) = (star ((star a) × b)) × (star a);
  
  (* Product-star-equation (a b)* = 1 + a (b a)* b *)
  prod_star : forall a b : A, star (a × b) = one + (a × (star (b × a) × b));
}.


Section Finite_stuff.
  Context `{C:ConwaySemiRing A zero one star}.
  Notation "x *" := (star x) (at level 30).
  Notation "1" := one.
  Notation "0" := zero.

Print ConwaySemiRing.

Lemma star_unfold : forall a, a* = 1 + (a × (a*)).
Proof.
  intros a.
  rewrite <- (one_right a) at 1.
  rewrite (prod_star a 1).
  rewrite (one_left a).
  rewrite (one_right (a *)).
  reflexivity.
Qed.

Lemma star_parenthesis : forall a b: A, a × (b × a)* = (a × b)* × a.
Proof.
Admitted.



Class OmegaSemiRing
(*  (A : Type)
  (mul : A -> A -> A) (one : A)
  (add : A -> A -> A) (zero : A)
  (star : A -> A)
  (multmonoid : Mult_Monoid A mul one)
  (plusmonoid : Plus_Monoid A add zero)
  (semiring : SemiRing A mul one add zero multmonoid plusmonoid) *)
  `(CSR : ConwaySemiRing A zero one star)
  (*(A_inf : Type)
  (add_inf : A_inf -> A_inf -> A_inf)
  (zero_inf : A_inf)*)
  `(PMI : Plus_Monoid A_inf zero_inf)

  (omega : A -> A_inf)
  (mul_scal : A -> A_inf -> A_inf)
  := {

  (* Additive structure add_inf*)
  (*add_inf_assoc : forall x y z : A_inf,
    add_inf x (add_inf y z) = add_inf (add_inf x y) z;

  add_inf_comm : forall x y : A_inf,
    add_inf x y = add_inf y x;

  add_inf_zero_left : forall x : A_inf,
    add_inf zero_inf x = x;

  add_inf_zero_right : forall x : A_inf,
    add_inf x zero_inf = x;*)

  (*mul_scal*)
  mul_scal_zero : forall a : A,
    mul_scal a zero_inf = zero_inf;

  mul_scal_dist : forall a : A, forall x y : A_inf,
    mul_scal a (x + y) = (mul_scal a x) + (mul_scal a y);

  mul_scal_assoc : forall a b : A, forall x : A_inf,
    mul_scal a (mul_scal b x) = mul_scal (a × b) x;

  (*omega*)

  (* a ^ω = a ⋅ (a ^ω); *)
  (*omega_fixpoint : forall a : A,
      omega a = mul_scal a (omega a);*)

  (* (a + b)^ω = (a* b)^ω + (a* b)* a^ω *)
  omega_sum : forall a b : A,
      omega (a + b) = (omega ((star a) × b)) + (mul_scal (star ((star a) × b)) (omega a));
  
 (* (a b)^ω = a (b a)^ω *)
  omega_product : forall a b : A,
      omega (a × b) = mul_scal a (omega (b × a))
}. 


Section Omega_stuff.
  Context `{O:OmegaSemiRing B zero_inf omega mul_scal}.
  Notation "x ⋅ y" := (mul_scal x y) (at level 52).
  Notation "x ^ω" := (omega x) (at level 32).

Print OmegaSemiRing.

Lemma omega_fixpoint : forall a : A, a ^ω = a ⋅ (a ^ω).
Proof.
Admitted.

Lemma test : forall a b : B, a + b = b + a.
Proof.
intros a b.
  rewrite plus_comm.
  reflexivity.
Qed.

Lemma test2: forall a b : A, a + b = b + a.
Proof.
  intros.
  rewrite plus_comm.
  reflexivity.
Qed.

End Omega_stuff.


End Finite_stuff.










