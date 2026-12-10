import EuclidAuto.Basic
import EuclidAuto.L_PGrotate
import EuclidAuto.L_collinear4
import EuclidAuto.L_diagonalsmeet
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_parallelNC
import EuclidAuto.L_triangletoparallelogram
import EuclidAuto.Prop34
import EuclidAuto.Prop35
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:37» (A D B C : 𝕄) (h1 : PR A D B C) :
    ET A B C D B C := by
  have h6 : CO A D A := Or.inr (Or.inl (show A = A by bk))
  have h7 : CO A D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  obtain ⟨E, h8⟩ := «lemma:triangletoparallelogram» C B A D A (by bk) h6
  obtain ⟨F, h11⟩ := «lemma:triangletoparallelogram» C B A D D (by bk) h7
  have h14 : PG E B C A := «lemma:PGrotate» A E B C (by bk)
  have h15 : PG F B C D := «lemma:PGrotate» D F B C (by bk)
  have h18 : NC C A D := («lemma:parallelNC» C B A D (by bk)).2.1
  have h21 : CO A F E := «lemma:collinear4» D A F E (by bk) (by bk) (by bk)
  have h24 : EF E B C A F B C D := «proposition:35» E B C A F D h14 h15 (by bk) (by bk)
  have h25 : TC B E A A C B := («proposition:34» E B C A h14).2.2.2.2
  have h26 : TC B F D D C B := («proposition:34» F B C D h15).2.2.2.2
  obtain ⟨M, h27⟩ := «lemma:diagonalsmeet» E B C A h14
  obtain ⟨m, h30⟩ := «lemma:diagonalsmeet» F B C D h15
  have h33 : CO B M A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B M A by bk)))))
  have h34 : CO B m D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B m D by bk)))))
  have h37 : PR E B C A := h14.1
  have h38 : NC E B A := («lemma:parallelNC» E B C A h37).2.2.2
  have h40 : OS E B A C := ⟨M, (show BE E M C by bk), (show CO B A M by bk), (show NC B A E by bk)⟩
  have h41 : OS C B A E := «lemma:oppositesidesymmetric» E B A C h40
  have h42 : PR D F B C := (show PG D F B C by bk).1
  have h43 : NC D F B := («lemma:parallelNC» D F B C h42).1
  have h45 : OS F B D C := ⟨m, (show BE F m C by bk), (show CO B D m by bk), (show NC B D F by bk)⟩
  have h46 : OS C B D F := «lemma:oppositesidesymmetric» F B D C h45
  have h47 : ET B E A A C B := «axiom:congruentequal» B E A A C B h25
  have h48 : ET B E A C B A := («axiom:ETpermutation» B E A A C B h47).1
  have h49 : ET C B A B E A := «axiom:ETsymmetric» B E A C B A h48
  have h50 : ET C B A B A E := («axiom:ETpermutation» C B A B E A h49).2.1
  have h51 : ET B F D D C B := «axiom:congruentequal» B F D D C B h26
  have h52 : ET B F D C B D := («axiom:ETpermutation» B F D D C B h51).1
  have h53 : ET C B D B F D := «axiom:ETsymmetric» B F D C B D h52
  have h54 : ET C B D B D F := («axiom:ETpermutation» C B D B F D h53).2.1
  have h56 : EF E B C A C B F D := («axiom:EFpermutation» E B C A F B C D (by bk)).2.2.2.2.2.1
  have h57 : EF C B F D E B C A := «axiom:EFsymmetric» E B C A C B F D h56
  have h58 : EF C B F D C B E A := («axiom:EFpermutation» C B F D E B C A h57).2.2.2.2.2.1
  have h59 : EF C B E A C B F D := «axiom:EFsymmetric» C B F D C B E A h58
  have h60 : ET C B A C B D := «axiom:halvesofequals» C B A E C B D F h50 h41 h54 h46 h59
  have h61 : ET C B A D B C := («axiom:ETpermutation» C B A C B D h60).2.2.2.1
  have h62 : ET D B C C B A := «axiom:ETsymmetric» C B A D B C h61
  have h63 : ET D B C A B C := («axiom:ETpermutation» D B C C B A h62).2.2.2.1
  have h64 : ET A B C D B C := «axiom:ETsymmetric» D B C A B C h63
  exact h64

end Euclid
