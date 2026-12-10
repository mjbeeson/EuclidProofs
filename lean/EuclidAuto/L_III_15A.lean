import EuclidAuto.Basic
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_partnotequalwhole
import EuclidAuto.L_radiiequal
import EuclidAuto.Prop20
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.15A» (J E P Q A D B C : 𝕄) (h1 : CI J E P Q) (h2 : ON A J) (h3 : ON D J) (h4 : BE A E D) (h5 : ON B J) (h6 : ON C J) (h7 : NE B C) (h8 : ¬(BE B E C)) :
    LT B C A D := by
  have h9 : EE E B E C := «lemma:radiiequal» J E P Q B C h1 h5 h6
  have h10 : EE E A E B := «lemma:radiiequal» J E P Q A B h1 h2 h5
  have h11 : EE E D E C := «lemma:radiiequal» J E P Q D C h1 h3 h6
  have h12 : NE E B := «lemma:centernotoncircle» J E P Q B h1 h5
  have h13 : NE E C := «lemma:centernotoncircle» J E P Q C h1 h6
  have h52 : NC B E C := by
    have hf : (CO B E C) → False := by
      intro h14
      have h15 : (B = E) ∨ (B = C) ∨ (E = C) ∨ (BE E B C) ∨ (BE B E C) ∨ (BE B C E) := h14
      have h51 : NC B E C := by
        rcases h15 with h17 | h23 | h28 | h33 | h39 | h44
        · have h21 : NC B E C := by
            have hf : (CO B E C) → False := by
              intro h18
              exact (show NE E B by bk) (show E = B by bk)
            exact nc_of_not_co hf
          exact h21
        · have h26 : NC B E C := by
            have hf : (CO B E C) → False := by
              intro h24
              exact (show NE B C by bk) h23
            exact nc_of_not_co hf
          exact h26
        · have h31 : NC B E C := by
            have hf : (CO B E C) → False := by
              intro h29
              exact (show NE E C by bk) h28
            exact nc_of_not_co hf
          exact h31
        · have h37 : NC B E C := by
            have hf : (CO B E C) → False := by
              intro h34
              have h35 : ¬(EE E B E C) := «lemma:partnotequalwhole» E B C h33
              exact h35 (show EE E B E C by bk)
            exact nc_of_not_co hf
          exact h37
        · have h42 : NC B E C := by
            have hf : (CO B E C) → False := by
              intro h40
              exact (show ¬(BE B E C) by bk) h39
            exact nc_of_not_co hf
          exact h42
        · have h49 : NC B E C := by
            have hf : (CO B E C) → False := by
              intro h45
              have h47 : ¬(EE E C E B) := «lemma:partnotequalwhole» E C B (by bk)
              exact h47 (show EE E C E B by bk)
            exact nc_of_not_co hf
          exact h49
      exact nc_co_false h51 h14
    exact nc_of_not_co hf
  have h54 : TR E B C := (show NC E B C by bk)
  have h55 : TG B E E C B C := «proposition:20» E B C h54
  obtain ⟨H, h56⟩ := id h55
  have h62 : EE E D E H := «lemma:congruencetransitive» E D E C E H h11 (by bk)
  have h63 : EE A D B H := «cn:sumofparts» A E B E D H (by bk) h62 h4 (by bk)
  have h65 : LT B C A D := «lemma:lessthancongruence» B C B H A D (by bk) (by bk)
  exact h65

end Euclid
