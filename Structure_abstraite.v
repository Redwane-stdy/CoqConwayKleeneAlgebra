Module NatList.

Inductive mot_a : Type :=
   | mot_vide
   | a
   | astar
   | cons (a : mot_a) (b : mot_a). 

Definition mot := (cons a astar).

Notation "a*" := astar.

Notation "a:a" := (cons a a).
 

(**  Un truc que j'ai vu en vif sur internet

Record SemiRing : Type := mkSemiRing {    
    K: Type;
    ident : K;
    compare : K -> K -> bool;
    (* you might need the property that:
    forall x y, compare x y = true -> x = y
     *)
    op1 : K -> K -> K;
    op2 : K -> K -> K
    (* and all the laws of semiring... *)
}.
**)


(**preve que a* = 1 + aa*  **)

