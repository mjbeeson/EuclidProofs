import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_Playfair
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_collinearparallel2
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_parallelNC
import EuclidAuto.Prop31
import EuclidAuto.Prop33
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:triangletoparallelogram» (D C E F A : 𝕄) (h1 : PR D C E F) (h2 : CO E F A) :
    ∃ X, (PG A X C D) ∧ (CO E F X) := by
  have h3 : NC D C E := («lemma:parallelNC» D C E F h1).1
  obtain ⟨B, h6⟩ := «lemma:extension» C D C D (by bk) (by bk)
  have h9 : NC C E F := («lemma:parallelNC» D C E F h1).2.2.1
  have h19 : NC B C A := by
    have hf : (CO B C A) → False := by
      intro h11
      have h12 : CO C D B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C D B by bk)))))
      have h15 : CO C A D := «lemma:collinear4» B C A D h11 (by bk) (by bk)
      have h17 : ME D C E F := ⟨A, (show NE D C by bk), (show NE E F by bk), (show CO D C A by bk), h2⟩
      obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h18'⟩ := id h1
      have h18 : ¬(ME D C E F) := h18'.2.2.2.2.2.2.2.2.1
      exact h18 h17
    exact nc_of_not_co hf
  obtain ⟨c, b, M, h20⟩ := «proposition:31» B D C A (by bk) h19
  have h26 : NC b B C := («lemma:parallelNC» c b B C (by bk)).2.2.1
  obtain ⟨R, h27⟩ := «postulate:Pasch-inner» b M B C D (by bk) (by bk) h26
  have h30 : BE C R c := «lemma:3.6b» C R M c (by bk) (by bk)
  have h32 : NC c b C := («lemma:parallelNC» c b B C (by bk)).2.2.2
  obtain ⟨Q, h34⟩ := «postulate:Pasch-inner» b A c C R (by bk) h30 (by bk)
  have h37 : BE b Q D := «lemma:3.6b» b Q R D (by bk) (by bk)
  have h39 : CO C D B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C D B by bk)))))
  have h41 : PR c b D C := «lemma:collinearparallel» c b B C D (by bk) (by bk) (by bk)
  have h43 : CO c A b := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE c A b by bk)))))
  have h46 : PR D C A b := «lemma:collinearparallel» D C c b A (by bk) (by bk) (by bk)
  have h51 : EE B D D B := «cn:equalityreverse» B D
  have h52 : EE A b D B := «lemma:congruencetransitive» A b B D D B (by bk) h51
  have h53 : EE A b C D := «lemma:congruencetransitive» A b D B C D h52 (by bk)
  have h57 : (PR b C A D) ∧ (EE b C A D) := «proposition:33» b A C D Q (by bk) (by bk) (by bk) (by bk)
  have h61 : PG A b C D := ⟨(show PR A b C D by bk), (show PR A D b C by bk)⟩
  have h66 : CO E F E := Or.inr (Or.inl (show E = E by bk))
  have h85 : CO E F b := by
    have hor : (A = F) ∨ (NE A F) := Classical.byCases (fun h : A = F => Or.inl h) (fun h => Or.inr h)
    rcases hor with h68 | h77
    · have h71 : NE A E := by have hr := (show NE F E by bk); subst h68; exact hr
      have h72 : PR D C A E := «lemma:collinearparallel2» D C E F A E (by bk) (by bk) h66 h71
      have h73 : CO A b E := «lemma:Playfair» D C A b E (by bk) h72
      have h74 : CO F b E := by subst h68; exact h73
      exact (show CO E F b by bk)
    · have h78 : PR D C A F := «lemma:collinearparallel» D C E F A (by bk) (by bk) h77
      have h79 : CO A b F := «lemma:Playfair» D C A b F (by bk) h78
      have h82 : CO F b E := «lemma:collinear4» A F b E (by bk) (by bk) h77
      exact (show CO E F b by bk)
  exact ⟨b, (show (PG A b C D) ∧ (CO E F b) by bk)⟩

end Euclid
