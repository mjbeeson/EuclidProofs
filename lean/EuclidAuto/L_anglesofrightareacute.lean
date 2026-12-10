import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_extension
import EuclidAuto.L_fivehelper
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_supplementofright
import EuclidAuto.Prop13
import EuclidAuto.Prop17
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesofrightareacute» (A B C : 𝕄) (h1 : RR A B C) :
    (AC B A C) ∧ (AC B C A) ∧ (AC C A B) ∧ (AC A C B) := by
  have h2 : NC A B C := «lemma:rightangleNC» A B C h1
  have h3 : TR A B C := h2
  obtain ⟨P, Q, R, h8⟩ := «proposition:17» A B C h3
  obtain ⟨U, h9⟩ := «lemma:extension» A B A B (by bk) (by bk)
  have h13 : RT A B C C B U := «proposition:13» U B A C (by bk) (by bk)
  have h14 : AO B C A C B U := «lemma:fivehelper» A B C B C A P Q R C B U h8 h13
  have h17 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h18 : SU A B C C U := ⟨h17, (show BE A B U by bk)⟩
  have h19 : (RR U B C) ∧ (RR C B U) := «lemma:supplementofright» A B C C U h18 h1
  have h21 : AC B C A := ⟨C, B, U, (show RR C B U by bk), h14⟩
  have h24 : AO A C B C B U := «lemma:angleorderrespectscongruence2» B C A C B U A C B h14 (by bk)
  have h25 : AC A C B := ⟨C, B, U, (show RR C B U by bk), h24⟩
  have h26 : RR C B A := «lemma:8.2» A B C h1
  have h28 : TR C B A := (show NC C B A by bk)
  obtain ⟨G, H, J, h29⟩ := «proposition:17» C B A h28
  obtain ⟨V, h30⟩ := «lemma:extension» C B C B (by bk) (by bk)
  have h33 : RT C B A A B V := «proposition:13» V B C A (by bk) h2
  have h34 : AO B A C A B V := «lemma:fivehelper» C B A B A C G H J A B V h29 h33
  have h37 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h38 : SU C B A A V := ⟨h37, (show BE C B V by bk)⟩
  have h39 : (RR V B A) ∧ (RR A B V) := «lemma:supplementofright» C B A A V h38 h26
  have h41 : AC B A C := ⟨A, B, V, (show RR A B V by bk), h34⟩
  have h44 : AO C A B A B V := «lemma:angleorderrespectscongruence2» B A C A B V C A B h34 (by bk)
  have h45 : AC C A B := ⟨A, B, V, (show RR A B V by bk), h44⟩
  exact (show (AC B A C) ∧ (AC B C A) ∧ (AC C A B) ∧ (AC A C B) by bk)

end Euclid
