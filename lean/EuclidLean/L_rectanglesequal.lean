import EuclidLean.Basic
import EuclidLean.L_Euclid4
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_parallelNC
import EuclidLean.L_rectangleparallelogram
import EuclidLean.Prop04
import EuclidLean.Prop34

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rectanglesequal» (A B C D a b c d : 𝕄) (h1 : RE A B C D) (h2 : RE a b c d) (h3 : EE A B a b) (h4 : EE B C b c) :
    EF A B C D a b c d := by
  have h5 : (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) ∧ (CR A C B D) := h1
  have h6 : RR D A B := h5.1
  have h7 : RR B C D := h5.2.2.1
  have h8 : CR A C B D := h5.2.2.2.2
  have h9 : (RR d a b) ∧ (RR a b c) ∧ (RR b c d) ∧ (RR c d a) ∧ (CR a c b d) := h2
  have h10 : RR d a b := h9.1
  have h11 : RR b c d := h9.2.2.1
  have h12 : CR a c b d := h9.2.2.2.2
  have h13 : PG A B C D := «lemma:rectangleparallelogram» A B C D h1
  have h14 : PG a b c d := «lemma:rectangleparallelogram» a b c d h2
  have h15 : (EE A D B C) ∧ (EE A B D C) ∧ (EA B A D D C B) ∧ (EA A D C C B A) ∧ (TC B A D D C B) := «proposition:34» A B C D h13
  have h16 : EE A D B C := h15.1
  have h17 : EE A B D C := h15.2.1
  have h18 : (EE a d b c) ∧ (EE a b d c) ∧ (EA b a d d c b) ∧ (EA a d c c b a) ∧ (TC b a d d c b) := «proposition:34» a b c d h14
  have h19 : EE a d b c := h18.1
  have h20 : EE a b d c := h18.2.1
  have h21 : EE A D b c := «lemma:congruencetransitive» A D B C b c h16 h4
  have h22 : EE b c a d := «lemma:congruencesymmetric» a d b c h19
  have h23 : EE A D a d := «lemma:congruencetransitive» A D b c a d h21 h22
  have h24 : EA D A B d a b := «lemma:Euclid4» D A B d a b h6 h10
  have h25 : PR A B C D := h13.1
  have h26 : PR a b c d := h14.1
  have h27 : NC A B D := («lemma:parallelNC» A B C D h25).2.2.2
  have h28 : NC a b d := («lemma:parallelNC» a b c d h26).2.2.2
  have h29 : EE D B d b := («proposition:04» A D a d B b h23 h3 h24).1
  have h30 : EE B D b d := («lemma:congruenceflip» D B d b h29).1
  have h31 : TR A B D := h27
  have h32 : TC A B D a b d := ⟨h3, h30, h23, h31⟩
  have h33 : ET A B D a b d := «axiom:congruentequal» A B D a b d h32
  have h34 : ET A B D b d a := («axiom:ETpermutation» A B D a b d h33).1
  have h35 : ET b d a A B D := «axiom:ETsymmetric» A B D b d a h34
  have h36 : ET b d a B D A := («axiom:ETpermutation» b d a A B D h35).1
  have h37 : ET B D A b d a := «axiom:ETsymmetric» b d a B D A h36
  have h38 : EE D C A B := «lemma:congruencesymmetric» A B D C h17
  have h39 : EE D C a b := «lemma:congruencetransitive» D C A B a b h38 h3
  have h40 : EE a b d c := h18.2.1
  have h41 : EE D C d c := «lemma:congruencetransitive» D C a b d c h39 h40
  have h42 : EE C D c d := («lemma:congruenceflip» D C d c h41).1
  have h43 : EA B C D b c d := «lemma:Euclid4» B C D b c d h7 h11
  have h44 : NC B C D := («lemma:parallelNC» A B C D h25).2.2.1
  have h45 : EE C B c b := («lemma:congruenceflip» B C b c h4).1
  have h46 : EE B D b d := h30
  have h47 : TR B C D := h44
  have h48 : TC B C D b c d := ⟨h4, h42, h46, h47⟩
  have h49 : ET B C D b c d := «axiom:congruentequal» B C D b c d h48
  have h50 : ET B C D b d c := («axiom:ETpermutation» B C D b c d h49).2.1
  have h51 : ET b d c B C D := «axiom:ETsymmetric» B C D b d c h50
  have h52 : ET b d c B D C := («axiom:ETpermutation» b d c B C D h51).2.1
  have h53 : ET B D C b d c := «axiom:ETsymmetric» b d c B D C h52
  obtain ⟨M, h54⟩ := id h8
  have h55 : BE A M C := h54.1
  have h56 : BE B M D := h54.2
  obtain ⟨m, h57⟩ := id h12
  have h58 : BE a m c := h57.1
  have h59 : BE b m d := h57.2
  have h60 : EF B A D C b a d c := «axiom:paste3» B D A b d a C c M m h37 h53 h55 (Or.inl h56) h58 (Or.inl h59)
  have h61 : EF B A D C a b c d := («axiom:EFpermutation» B A D C b a d c h60).2.2.2.1
  have h62 : EF a b c d B A D C := «axiom:EFsymmetric» B A D C a b c d h61
  have h63 : EF a b c d A B C D := («axiom:EFpermutation» a b c d B A D C h62).2.2.2.1
  have h64 : EF A B C D a b c d := «axiom:EFsymmetric» a b c d A B C D h63
  exact h64

end Euclid
