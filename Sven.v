(*
There is also a semiring in the standard library.
But I don't know how to use it.
Require Import Ring.*)

Record ConwayStarSemiAnneau : Type := {
  K : Type;
  zero : K;
  un : K;
  add : K -> K -> K;
  mult : K -> K -> K;
  star : K -> K;

  (* Propri\u00e9t\u00e9s *)
  add_assoc : forall a b c : K, add a (add b c) = add (add a b) c;
  add_comm : forall a b : K, add a b = add b a;
  add_zero_neutre : forall a : K, add a zero = a;
  mult_assoc : forall a b c : K, mult a (mult b c) = mult (mult a b) c;
  (* you were missing those rules for the other direction (mult not commutative) *)
  mult_un_neutre_r : forall a : K, mult a un = a;
  mult_un_neutre_l : forall a : K, mult un a = a;
  distributivite_gauche : forall a b c : K, mult a (add b c) = add (mult a b) (mult a c);
  distributivite_droite : forall a b c : K, mult (add a b) c = add (mult a c) (mult b c);
  (* you were missing those rules for the other direction (mult not commutative) *)
  mult_zero_absorbant_r : forall a : K, mult a zero = zero;
  mult_zero_absorbant_l : forall a : K, mult zero a = zero;

  sum_star : forall a b : K, mult (star (mult (star a) b)) (star a) = star (add a b);
  product_star : forall a b : K, add un (mult a (mult (star (mult b a) ) b)) = star (mult a b);
}.

Declare Scope ConwayStarSemiAnneau.

(* I am not sure about notations. Maybe we need to define left associativity? *)
Notation "x ⊗ y" := (mult x y) (at level 40).
Notation "x ⊕ y" := (add x y) (at level 50).
(* try \otimes then Shift+Space to write ⊗
then the same with \oplus for ⊕ *)

(* I don't know if this notation works :
Notation "x *" := (star x) (at level 30).*)


(* From here on, it fails for me. 
  But how can one proof general lemmas about semirings?
  I would like to be able to proof statements that hold for all semirings (not just bool for example.
*)
Lemma example : forall x : ConwayStarSemiAnneau, un ⊗ x = x ⊕ 0.
(* It seems that neither type K nor ConwayStarSemiAnneau works here as type :( *)

Lemma conway_plus_star : forall a : ConwayStarSemiAnneau, un ⊕ (a ⊗ (star a)) =  star a.
(* same here *)

(* can you make it work ? *)