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

Class star_operation (A:Type) := star_op : A->A.
Notation "x *" := (star_op x)  (at level 30): M_scope.

Class scalar_mult (A:Type) (A_inf:Type) := mul_scal : A->A_inf->A_inf.
Notation "x ⋅ y" := (mul_scal x y)  (at level 40, left associativity): M_scope.

Class omega_power (A:Type) (A_inf:Type) := omega : A->A_inf.
Notation "x ^ω" := (omega x) (at level 30): M_scope.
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

Class ConwaySemiRing `(SR:SemiRing A zero one ) (star : star_operation A) := {
  
  sum_star : forall a b : A, (a + b)* = (((a*) × b)*) × (a*);
  prod_star : forall a b : A, (a × b)* = one + (a × (((b × a)*) × b))
}.


Section Finite_stuff.
  Context `{C:ConwaySemiRing A zero one}.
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

  Lemma example : forall a : A, 1 × a = a + 0.
  Proof.
    intro a.
    rewrite one_left. (* 1 × a = a *)
    rewrite zero_right.        (* a + 0 = a *)
    reflexivity.
  Qed.



Lemma star_parenthesis : forall a b: A, a × (b × a)* = (a × b)* × a.
Proof.
  intros a b.

  rewrite -> prod_star.
  rewrite mult_assoc.
  rewrite left_distrib.
  rewrite mult_assoc.
  rewrite mult_assoc.
  rewrite one_right at 1.
  replace a with (1 × a) at 1 by apply one_left.
  rewrite <- right_distrib.
  rewrite <- star_unfold.
  reflexivity.
  
Qed.



Class OmegaSemiRing

  `(CSR : ConwaySemiRing A zero one)
  `(PMI : Plus_Monoid A_inf zero_inf)

  (omega : omega_power A A_inf)
  (mul_scal : scalar_mult A A_inf)
  := {


  (*mul_scal*)
  zero_right_mul_scal : forall a : A,
     a ⋅ zero_inf = zero_inf;

  zero_left_mul_scal : forall x : A_inf,
     zero ⋅ x = zero_inf;

  left_distrib_mul_scal : forall a : A, forall x y : A_inf,
     a ⋅ (x + y) = (a ⋅ x) + (a ⋅ y);

  right_distrib_mul_scal : forall a b : A, forall x : A_inf,
     (a + b) ⋅ x = (a ⋅ x) + (b ⋅ x);

  mul_scal_assoc : forall a b : A, forall x : A_inf,
     a ⋅ (b ⋅ x) = (a × b) ⋅ x;

  
  one_mul_scal : forall x : A_inf,
     one ⋅ x = x;
  

  (*omega*)

  omega_sum : forall a b : A,
     (a + b)^ω = (a* × b)^ω + (a* × b)* ⋅ a^ω;
  
  omega_product : forall a b : A,
      (a × b)^ω = a ⋅ (b × a)^ω 

}. 


Section Omega_stuff.
  Context `{O:OmegaSemiRing B zero_inf}.

Print OmegaSemiRing.

Lemma omega_fixpoint : forall a : A, a ^ω = a ⋅ (a ^ω).
Proof.
  intros a.
  rewrite <- (one_right a) at 1.
  rewrite omega_product.
  rewrite one_left.
  reflexivity.
Qed.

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

Lemma omega_term1: forall a b : A, (a* × b × b* × a)* × a* ⋅ b^ω = (b* × a × a* × b)* ⋅ b^ω.
Proof.
  intros a b.  
  Admitted.
Lemma omega_term2: forall a b : A, (a* × b × b* × a)* ⋅ a^ω = (a* × b)* ⋅ a^ω.
Proof.
  Admitted.

Lemma omega_term3: forall a b : A, (a* × b × b* × a)^ω = (b* × a × a* × b)^ω.
Proof.
  Admitted.

(* Probably not provable with the current axioms *)
Lemma double_loop: forall a : A, (a × a)^ω = a^ω.
Proof.
  Admitted.


End Omega_stuff.


End Finite_stuff.










