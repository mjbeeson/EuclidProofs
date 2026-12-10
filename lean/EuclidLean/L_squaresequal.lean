import EuclidLean.Basic
import EuclidLean.L_Euclid4
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_parallelNC
import EuclidLean.L_squareparallelogram
import EuclidLean.L_squarerectangle
import EuclidLean.Prop04

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:squaresequal» (A B a b C D c d : 𝕄) (h1 : EE A B a b) (h2 : SQ A B C D) (h3 : SQ a b c d) :
    EF A B C D a b c d := by
  have h4 : RR D A B := h2.2.2.2.1
  have h5 : RR d a b := h3.2.2.2.1
  have h6 : EA D A B d a b := «lemma:Euclid4» D A B d a b h4 h5
  have h7 : EE A B D A := h2.2.2.1
  have h8 : EE a b d a := h3.2.2.1
  have h9 : EE D A A B := «lemma:congruencesymmetric» A B D A h7
  have h10 : EE D A a b := «lemma:congruencetransitive» D A A B a b h9 h1
  have h11 : EE D A d a := «lemma:congruencetransitive» D A a b d a h10 h8
  have h12 : PG A B C D := «lemma:squareparallelogram» A B C D h2
  have h13 : PG a b c d := «lemma:squareparallelogram» a b c d h3
  have h14 : PR A B C D := h12.1
  have h15 : PR a b c d := h13.1
  have h16 : NC A B D := («lemma:parallelNC» A B C D h14).2.2.2
  have h17 : NC a b d := («lemma:parallelNC» a b c d h15).2.2.2
  have h18 : EE A D a d := («lemma:congruenceflip» D A d a h11).1
  have h19 : EE D B d b := («proposition:04» A D a d B b h18 h1 h6).1
  have h20 : EE B D b d := («lemma:congruenceflip» D B d b h19).1
  have h21 : TR A B D := h16
  have h22 : TC A B D a b d := ⟨h1, h20, h18, h21⟩
  have h23 : ET A B D a b d := «axiom:congruentequal» A B D a b d h22
  have h24 : ET A B D b d a := («axiom:ETpermutation» A B D a b d h23).1
  have h25 : ET b d a A B D := «axiom:ETsymmetric» A B D b d a h24
  have h26 : ET b d a B D A := («axiom:ETpermutation» b d a A B D h25).1
  have h27 : ET B D A b d a := «axiom:ETsymmetric» b d a B D A h26
  have h28 : EE A B B C := h2.2.1
  have h29 : EE a b b c := h3.2.1
  have h30 : EE A B C D := h2.1
  have h31 : EE a b c d := h3.1
  have h32 : EE B C A B := «lemma:congruencesymmetric» A B B C h28
  have h33 : EE B C a b := «lemma:congruencetransitive» B C A B a b h32 h1
  have h34 : EE B C b c := «lemma:congruencetransitive» B C a b b c h33 h29
  have h35 : EE C D A B := «lemma:congruencesymmetric» A B C D h30
  have h36 : EE C D a b := «lemma:congruencetransitive» C D A B a b h35 h1
  have h37 : EE C D c d := «lemma:congruencetransitive» C D a b c d h36 h31
  have h38 : NC B C D := («lemma:parallelNC» A B C D h14).2.2.1
  have h39 : TR B C D := h38
  have h40 : TC B C D b c d := ⟨h34, h37, h20, h39⟩
  have h41 : ET B C D b c d := «axiom:congruentequal» B C D b c d h40
  have h42 : ET B C D b d c := («axiom:ETpermutation» B C D b c d h41).2.1
  have h43 : ET b d c B C D := «axiom:ETsymmetric» B C D b d c h42
  have h44 : ET b d c B D C := («axiom:ETpermutation» b d c B C D h43).2.1
  have h45 : ET B D C b d c := «axiom:ETsymmetric» b d c B D C h44
  have h46 : RE A B C D := «lemma:squarerectangle» A B C D h2
  have h47 : CR A C B D := h46.2.2.2.2
  obtain ⟨M, h48⟩ := id h47
  have h49 : BE A M C := h48.1
  have h50 : BE B M D := h48.2
  have h51 : RE a b c d := «lemma:squarerectangle» a b c d h3
  have h52 : CR a c b d := h51.2.2.2.2
  obtain ⟨m, h53⟩ := id h52
  have h54 : BE a m c := h53.1
  have h55 : BE b m d := h53.2
  have h56 : ET B D A b d a := h27
  have h57 : ET B D C b d c := h45
  have h58 : EF B A D C b a d c := «axiom:paste3» B D A b d a C c M m h56 h57 h49 (Or.inl h50) h54 (Or.inl h55)
  have h59 : EF B A D C a b c d := («axiom:EFpermutation» B A D C b a d c h58).2.2.2.1
  have h60 : EF a b c d B A D C := «axiom:EFsymmetric» B A D C a b c d h59
  have h61 : EF a b c d A B C D := («axiom:EFpermutation» a b c d B A D C h60).2.2.2.1
  have h62 : EF A B C D a b c d := «axiom:EFsymmetric» a b c d A B C D h61
  exact h62

end Euclid
