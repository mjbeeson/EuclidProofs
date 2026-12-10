import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_diagonalsmeet
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_equaltorightisright
import EuclidAuto.L_extension
import EuclidAuto.L_parallelNC
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_supplementofright
import EuclidAuto.Prop29C
import EuclidAuto.Prop34
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:PGrectangle» (A C D B : 𝕄) (h1 : PG A C D B) (h2 : RR B A C) :
    RE A C D B := by
  have h3 : (EE A B C D) ∧ (EE A C B D) ∧ (EA C A B B D C) ∧ (EA A B D D C A) ∧ (TC C A B B D C) := «proposition:34» A C D B h1
  have h6 : PR A C D B := h1.1
  have h7 : NC A C B := («lemma:parallelNC» A C D B h6).2.2.2
  have h11 : RR C A B := «lemma:8.2» B A C h2
  have h15 : EA B A C B D C := «lemma:equalanglestransitive» B A C C A B B D C (by bk) (by bk)
  have h17 : RR B D C := «lemma:equaltorightisright» B A C B D C h2 (by bk)
  have h18 : RR C D B := «lemma:8.2» B D C h17
  have h20 : PR A B C D := h1.2
  have h21 : TP A B C D := «lemma:paralleldef2B» A B C D h20
  have h22 : SS C D A B := h21.2.2.2
  obtain ⟨E, h23⟩ := «lemma:extension» B A A B (by bk) (by bk)
  have h26 : RT C A B A B D := («proposition:29C» A C B D E (by bk) h22 (by bk)).2
  obtain ⟨p, q, t, r, s, h27⟩ := id h26
  have h32 : RR p q r := «lemma:equaltorightisright» C A B p q r h11 (by bk)
  have h33 : RR s q t := («lemma:supplementofright» p q r s t (by bk) h32).2
  have h34 : RR A B D := «lemma:equaltorightisright» s q t A B D h33 (by bk)
  have h35 : RR D B A := «lemma:8.2» A B D h34
  have h37 : RR D C A := «lemma:equaltorightisright» A B D D C A h34 (by bk)
  have h38 : RR A C D := «lemma:8.2» D C A h37
  obtain ⟨M, h39⟩ := «lemma:diagonalsmeet» A C D B h1
  have h42 : CR A D C B := ⟨M, (show BE A M D by bk), (show BE C M B by bk)⟩
  have h44 : RE A C D B := ⟨h2, h38, h18, h35, h42⟩
  exact h44

end Euclid
