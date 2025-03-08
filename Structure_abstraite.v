Module NatList.

Inductive mot_a : Type :=
   | mot_vide
   | a
   | astar
   | cons (a : mot_a) (b : mot_a). 

Definition mot := (cons a astar).

Notation "a*" := astar.

Notation "a:a" := (cons a a).
 




(**preve que a* = 1 + aa*  **)

