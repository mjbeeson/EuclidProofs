import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_PGrotate
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_diagonalsmeet
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_triangletoparallelogram
import EuclidLean.Prop34
import EuclidLean.Prop35

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:37» (A D B C : 𝕄) (h1 : PR A D B C) :
    ET A B C D B C := by
  have h2 : PR B C A D := «lemma:parallelsymmetric» A D B C h1
  have h3 : PR C B A D := («lemma:parallelflip» B C A D h2).1
  have h4 : A = A := «cn:equalityreflexive» A
  have h5 : D = D := «cn:equalityreflexive» D
  have h6 : CO A D A := Or.inr (Or.inl h4)
  have h7 : CO A D D := Or.inr (Or.inr (Or.inl h5))
  obtain ⟨E, h8⟩ := «lemma:triangletoparallelogram» C B A D A h3 h6
  have h9 : PG A E B C := h8.1
  have h10 : CO A D E := h8.2
  obtain ⟨F, h11⟩ := «lemma:triangletoparallelogram» C B A D D h3 h7
  have h12 : PG D F B C := h11.1
  have h13 : CO A D F := h11.2
  have h14 : PG E B C A := «lemma:PGrotate» A E B C h9
  have h15 : PG F B C D := «lemma:PGrotate» D F B C h12
  have h16 : CO D A F := («lemma:collinearorder» A D F h13).1
  have h17 : CO D A E := («lemma:collinearorder» A D E h10).1
  have h18 : NC C A D := («lemma:parallelNC» C B A D h3).2.1
  have h19 : NE A D := («lemma:NCdistinct» C A D h18).2.1
  have h20 : NE D A := «lemma:inequalitysymmetric» A D h19
  have h21 : CO A F E := «lemma:collinear4» D A F E h16 h17 h20
  have h22 : CO E A D := («lemma:collinearorder» A D E h10).2.2.1
  have h23 : CO E A F := («lemma:collinearorder» A F E h21).2.2.1
  have h24 : EF E B C A F B C D := «proposition:35» E B C A F D h14 h15 h23 h22
  have h25 : TC B E A A C B := («proposition:34» E B C A h14).2.2.2.2
  have h26 : TC B F D D C B := («proposition:34» F B C D h15).2.2.2.2
  obtain ⟨M, h27⟩ := «lemma:diagonalsmeet» E B C A h14
  have h28 : BE E M C := h27.1
  have h29 : BE B M A := h27.2
  obtain ⟨m, h30⟩ := «lemma:diagonalsmeet» F B C D h15
  have h31 : BE F m C := h30.1
  have h32 : BE B m D := h30.2
  have h33 : CO B M A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h29))))
  have h34 : CO B m D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h32))))
  have h35 : CO B A M := («lemma:collinearorder» B M A h33).2.2.2.1
  have h36 : CO B D m := («lemma:collinearorder» B m D h34).2.2.2.1
  have h37 : PR E B C A := h14.1
  have h38 : NC E B A := («lemma:parallelNC» E B C A h37).2.2.2
  have h39 : NC B A E := («lemma:NCorder» E B A h38).2.1
  have h40 : OS E B A C := ⟨M, h28, h35, h39⟩
  have h41 : OS C B A E := «lemma:oppositesidesymmetric» E B A C h40
  have h42 : PR D F B C := h12.1
  have h43 : NC D F B := («lemma:parallelNC» D F B C h42).1
  have h44 : NC B D F := («lemma:NCorder» D F B h43).2.2.1
  have h45 : OS F B D C := ⟨m, h31, h36, h44⟩
  have h46 : OS C B D F := «lemma:oppositesidesymmetric» F B D C h45
  have h47 : ET B E A A C B := «axiom:congruentequal» B E A A C B h25
  have h48 : ET B E A C B A := («axiom:ETpermutation» B E A A C B h47).1
  have h49 : ET C B A B E A := «axiom:ETsymmetric» B E A C B A h48
  have h50 : ET C B A B A E := («axiom:ETpermutation» C B A B E A h49).2.1
  have h51 : ET B F D D C B := «axiom:congruentequal» B F D D C B h26
  have h52 : ET B F D C B D := («axiom:ETpermutation» B F D D C B h51).1
  have h53 : ET C B D B F D := «axiom:ETsymmetric» B F D C B D h52
  have h54 : ET C B D B D F := («axiom:ETpermutation» C B D B F D h53).2.1
  have h55 : EF E B C A F B C D := h24
  have h56 : EF E B C A C B F D := («axiom:EFpermutation» E B C A F B C D h55).2.2.2.2.2.1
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
