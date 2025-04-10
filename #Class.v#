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


Class OmegaSemiRing
  (A : Type)
  (mult : A -> A -> A) (one : A) 
  (plus : A -> A -> A) (zero : A) 
  (star : A -> A)
  (multmonoid : Mult_Monoid A mult one)
  (plusmonoid : Plus_Monoid A plus zero)
  (semiring : SemiRing A mult one plus zero multmonoid plusmonoid)
  (starsemiring : StarSemiRing A mult one plus zero star multmonoid plusmonoid semiring)
  
  (A_inf : Type)
  (plus_inf : A_inf -> A_inf -> A_inf)
  (mult_inf : A_inf -> A_inf -> A_inf)
  (zero_inf : A_inf)
  (one_inf : A_inf)
  (omega : A -> A_inf)
  (mult_scal : A -> A_inf -> A_inf)
  := {

  (* Additive structure plus_inf*)
  plus_inf_assoc : forall x y z : A_inf,
    plus_inf x (plus_inf y z) = plus_inf (plus_inf x y) z;

  plus_inf_comm : forall x y : A_inf,
    plus_inf x y = plus_inf y x;

  plus_inf_zero_left : forall x : A_inf,
    plus_inf zero_inf x = x;

  plus_inf_zero_right : forall x : A_inf,
    plus_inf x zero_inf = x;

  (* Multiplicative structure plus_inf*)
  mult_inf_assoc : forall x y z : A_inf,
    mult_inf x (mult_inf y z) = mult_inf (mult_inf x y) z;

  mult_inf_one_left : forall x : A_inf,
    mult_inf one_inf x = x;

  mult_inf_one_right : forall x : A_inf,
    mult_inf x one_inf = x;

  mult_inf_zero_left : forall x : A_inf,
    mult_inf zero_inf x = zero_inf;

  mult_inf_zero_right : forall x : A_inf,
    mult_inf x zero_inf = zero_inf;

  (* Distributivity mult_inf*)
  mult_inf_dist_left : forall x y z : A_inf,
    mult_inf x (plus_inf y z) = plus_inf (mult_inf x y) (mult_inf x z);

  mult_inf_dist_right : forall x y z : A_inf,
    mult_inf (plus_inf x y) z = plus_inf (mult_inf x z) (mult_inf y z);

  (*mult_scal*)
  mult_scal_zero : forall a : A,
    mult_scal a zero_inf = zero_inf;

  mult_scal_dist : forall a : A, forall x y : A_inf,
    mult_scal a (plus_inf x y) = plus_inf (mult_scal a x) (mult_scal a y);

  mult_scal_assoc : forall a b : A, forall x : A_inf,
    mult_scal a (mult_scal b x) = mult_scal (mult a b) x;

  (*omega*)

  omega_fixpoint : forall a : A,
      omega a = mult_scal a (omega a);

  omega_sum : forall a b : A, (* (a+b)^w = (a*b)^w + (a*b)* a^w  les * sont tous des fois mais jsp si ca doit etre des kleene star *)
      omega (plus a b) = plus_inf (omega (mult a b)) (mult_scal (mult a b) (omega a));
        
  omega_product : forall a b : A,
      omega (mult a b) = mult_scal a (omega (mult b a))
}.

























