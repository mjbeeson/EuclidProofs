import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_diagonalsmeet
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equaltorightisright
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelflip
import EuclidLean.L_supplementofright
import EuclidLean.Prop29C
import EuclidLean.Prop34

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:PGrectangle» (A C D B : 𝕄) (h1 : PG A C D B) (h2 : RR B A C) :
    RE A C D B := by
  have h3 : (EE A B C D) ∧ (EE A C B D) ∧ (EA C A B B D C) ∧ (EA A B D D C A) ∧ (TC C A B B D C) := «proposition:34» A C D B h1
  have h4 : EA C A B B D C := h3.2.2.1
  have h5 : EA A B D D C A := h3.2.2.2.1
  have h6 : PR A C D B := h1.1
  have h7 : NC A C B := («lemma:parallelNC» A C D B h6).2.2.2
  have h8 : NC A B C := («lemma:NCorder» A C B h7).2.2.2.1
  have h9 : NC C A B := («lemma:NCorder» A C B h7).1
  have h10 : EA C A B B A C := «lemma:ABCequalsCBA» C A B h9
  have h11 : RR C A B := «lemma:8.2» B A C h2
  have h12 : NE A B := («lemma:NCdistinct» A B C h8).1
  have h13 : NE B A := «lemma:inequalitysymmetric» A B h12
  have h14 : EA B A C C A B := «lemma:equalanglessymmetric» C A B B A C h10
  have h15 : EA B A C B D C := «lemma:equalanglestransitive» B A C C A B B D C h14 h4
  have h16 : EA B D C B A C := «lemma:equalanglessymmetric» B A C B D C h15
  have h17 : RR B D C := «lemma:equaltorightisright» B A C B D C h2 h16
  have h18 : RR C D B := «lemma:8.2» B D C h17
  have h19 : PR A C B D := («lemma:parallelflip» A C D B h6).2.1
  have h20 : PR A B C D := h1.2
  have h21 : TP A B C D := «lemma:paralleldef2B» A B C D h20
  have h22 : SS C D A B := h21.2.2.2
  obtain ⟨E, h23⟩ := «lemma:extension» B A A B h13 h12
  have h24 : BE B A E := h23.1
  have h25 : BE E A B := «axiom:betweennesssymmetry» B A E h24
  have h26 : RT C A B A B D := («proposition:29C» A C B D E h19 h22 h25).2
  obtain ⟨p, q, t, r, s, h27⟩ := id h26
  have h28 : SU p q r s t := h27.1
  have h29 : EA C A B p q r := h27.2.1
  have h30 : EA A B D s q t := h27.2.2
  have h31 : EA p q r C A B := «lemma:equalanglessymmetric» C A B p q r h29
  have h32 : RR p q r := «lemma:equaltorightisright» C A B p q r h11 h31
  have h33 : RR s q t := («lemma:supplementofright» p q r s t h28 h32).2
  have h34 : RR A B D := «lemma:equaltorightisright» s q t A B D h33 h30
  have h35 : RR D B A := «lemma:8.2» A B D h34
  have h36 : EA D C A A B D := «lemma:equalanglessymmetric» A B D D C A h5
  have h37 : RR D C A := «lemma:equaltorightisright» A B D D C A h34 h36
  have h38 : RR A C D := «lemma:8.2» D C A h37
  obtain ⟨M, h39⟩ := «lemma:diagonalsmeet» A C D B h1
  have h40 : BE A M D := h39.1
  have h41 : BE C M B := h39.2
  have h42 : CR A D C B := ⟨M, h40, h41⟩
  have h43 : (RR B A C) ∧ (RR A C D) ∧ (RR C D B) ∧ (RR D B A) ∧ (CR A D C B) := ⟨h2, h38, h18, h35, h42⟩
  have h44 : RE A C D B := ⟨h2, h38, h18, h35, h42⟩
  exact h44

end Euclid
