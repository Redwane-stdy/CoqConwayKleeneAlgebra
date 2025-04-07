Require Import Bool.
Require Import Coq.Strings.String.
Require Import Coq.Sets.Ensembles.


Class Semiring := {
  K : Type;
  zero : K;
  one : K;
  add : K -> K -> K;
  mul : K -> K -> K;

  (* Properties *)
  add_assoc : forall a b c : K, add a (add b c) = add (add a b) c;
  add_comm : forall a b : K, add a b = add b a;
  add_zero_neutral : forall a : K, add a zero = a;
  mul_assoc : forall a b c : K, mul a (mul b c) = mul (mul a b) c;
  mul_one_neutral : forall a : K, mul a one = a;
  distrib_left : forall a b c : K, mul a (add b c) = add (mul a b) (mul a c);
  distrib_right : forall a b c : K, mul (add a b) c = add (mul a c) (mul b c);
  mul_zero_absorb : forall a : K, mul a zero = zero
}.

Class ConwaySemiring `{Semiring} := {
  kleene_star : K -> K;
  
  (* Conway Axioms *)
  star_unfoldr : forall a : K, kleene_star a = add one (mul a (kleene_star a));
  star_fixpoint : forall a b : K, mul a b = b -> mul (kleene_star a) b = b
}.

Class OmegaConwaySemiring `{ConwaySemiring} := {
  omega_power : K -> K;

  (* Omega Conway Axioms *)
  omega_fixpoint : forall a : K, omega_power a = mul a (omega_power a)
}.

(* Instance: Boolean Semiring {true, false}, OR as addition, AND as multiplication *)
Instance BoolSemiring : Semiring := {
  K := bool;
  zero := false;
  one := true;
  add := orb;
  mul := andb;
  
  add_assoc := orb_assoc;
  add_comm := orb_comm;
  add_zero_neutral := orb_false_r;
  mul_assoc := andb_assoc;
  mul_one_neutral := andb_true_r;
  distrib_left := andb_orb_distrib_r;
  distrib_right := andb_orb_distrib_l;
  mul_zero_absorb := andb_false_r
}.

(* Instance: Regular Languages with union, concatenation, and Kleene star *)
Require Import Coq.Sets.Ensembles.


(* C'est quoi la multiplication pour les langages r\u00e9guliers *)
(* Il faut regarder comment on utilise les ensembles et les String en coq *)

(* Erreurs a la compilation donc je commente

Instance RegLangSemiring : Semiring := {
  K := Ensemble string;
  zero := Empty_set string;
  one := Singleton string EmptyString;
  add := Union string;
  mul := fun L1 L2 => fun w => exists u v, L1 u /\ L2 v /\ w = u + v;
  
  add_assoc := fun A B C => Extensionality_Ensembles _ (Union_assoc _ _ _);
  add_comm := fun A B => Extensionality_Ensembles _ (Union_commutative _ _);
  add_zero_neutral := fun A => Extensionality_Ensembles _ (Union_Empty_set_neutral _);
  mul_assoc := fun A B C => Extensionality_Ensembles _ (concat_assoc _ _ _);
  mul_one_neutral := fun A => Extensionality_Ensembles _ (concat_singleton_neutral _);
  distrib_left := fun A B C => Extensionality_Ensembles _ (concat_distrib_left _ _ _);
  distrib_right := fun A B C => Extensionality_Ensembles _ (concat_distrib_right _ _ _);
  mul_zero_absorb := fun A => Extensionality_Ensembles _ (concat_empty_absorb _)
}.

*)  


(* erreur a la compil

(* Define Kleene star for Regular Languages *)
Fixpoint kleene {X} (R : Ensemble X) : Ensemble X :=
  Union X (Singleton X Singleton string EmptyString) (fun w => exists u v, R u /\ kleene R v /\ w = u ++ v).


Instance RegLangConwaySemiring : ConwaySemiring := {
  base_semiring := RegLangSemiring;
  kleene_star := kleene;
  
  star_unfoldr := fun A => Extensionality_Ensembles _ (kleene_unfold _);
  star_fixpoint := fun A B H => Extensionality_Ensembles _ (kleene_fixpoint _ _ H)
}.

*)
