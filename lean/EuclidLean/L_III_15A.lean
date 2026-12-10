import EuclidLean.Basic
import EuclidLean.L_NCorder
import EuclidLean.L_centernotoncircle
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_partnotequalwhole
import EuclidLean.L_radiiequal
import EuclidLean.Prop20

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
              have h19 : E = B := «lemma:equalitysymmetric» B E h17
              have h20 : NE E B := h12
              exact h20 h19
            exact nc_of_not_co hf
          exact h21
        · have h26 : NC B E C := by
            have hf : (CO B E C) → False := by
              intro h24
              have h25 : NE B C := h7
              exact h25 h23
            exact nc_of_not_co hf
          exact h26
        · have h31 : NC B E C := by
            have hf : (CO B E C) → False := by
              intro h29
              have h30 : NE E C := h13
              exact h30 h28
            exact nc_of_not_co hf
          exact h31
        · have h37 : NC B E C := by
            have hf : (CO B E C) → False := by
              intro h34
              have h35 : ¬(EE E B E C) := «lemma:partnotequalwhole» E B C h33
              have h36 : EE E B E C := h9
              exact h35 h36
            exact nc_of_not_co hf
          exact h37
        · have h42 : NC B E C := by
            have hf : (CO B E C) → False := by
              intro h40
              have h41 : ¬(BE B E C) := h8
              exact h41 h39
            exact nc_of_not_co hf
          exact h42
        · have h49 : NC B E C := by
            have hf : (CO B E C) → False := by
              intro h45
              have h46 : BE E C B := «axiom:betweennesssymmetry» B C E h44
              have h47 : ¬(EE E C E B) := «lemma:partnotequalwhole» E C B h46
              have h48 : EE E C E B := «lemma:congruencesymmetric» E B E C h9
              exact h47 h48
            exact nc_of_not_co hf
          exact h49
      exact nc_co_false h51 h14
    exact nc_of_not_co hf
  have h53 : NC E B C := («lemma:NCorder» B E C h52).1
  have h54 : TR E B C := h53
  have h55 : TG B E E C B C := «proposition:20» E B C h54
  obtain ⟨H, h56⟩ := id h55
  have h57 : BE B E H := h56.1
  have h58 : EE E H E C := h56.2.1
  have h59 : LT B C B H := h56.2.2
  have h60 : EE A E B E := («lemma:congruenceflip» E A E B h10).1
  have h61 : EE E C E H := «lemma:congruencesymmetric» E H E C h58
  have h62 : EE E D E H := «lemma:congruencetransitive» E D E C E H h11 h61
  have h63 : EE A D B H := «cn:sumofparts» A E B E D H h60 h62 h4 h57
  have h64 : EE B H A D := «lemma:congruencesymmetric» A D B H h63
  have h65 : LT B C A D := «lemma:lessthancongruence» B C B H A D h59 h64
  exact h65

end Euclid
