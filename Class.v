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










