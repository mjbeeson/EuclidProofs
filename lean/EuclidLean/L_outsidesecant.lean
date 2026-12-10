import EuclidLean.Basic
import EuclidLean.L_III_02converse
import EuclidLean.L_collinearmidpoint
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_nothreeoncircle
import EuclidLean.L_oncircle
import EuclidLean.L_trichotomy1

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:outsidesecant» (J E P Q B C X : 𝕄) (h1 : CI J E P Q) (h2 : NE P Q) (h3 : ON B J) (h4 : ON C J) (h5 : NE B C) (h6 : CO B C X) (h7 : NE X B) (h8 : NE X C) (h9 : ¬(BE B X C)) :
    LT P Q E X := by
  have h12 : EE E B P Q := «lemma:oncircle» J E P Q B h1 h2 h3
  have h13 : EE E C P Q := «lemma:oncircle» J E P Q C h1 h2 h4
  have h14 : EE P Q E C := «lemma:congruencesymmetric» E C P Q h13
  have h15 : EE E B E C := «lemma:congruencetransitive» E B P Q E C h12 h14
  have h16 : EE B E E C := («lemma:congruenceflip» E B E C h15).2.1
  have h25 : NE E X := by
    intro h21
    have h22 : CO B C E := by subst h21; exact h6
    have h23 : BE B E C := («lemma:collinearmidpoint» B C E h22 h5 h16).1
    have h24 : BE B X C := by subst h21; exact h23
    exact h9 h24
  have h41 : LT P Q E X := by
    have hf : (¬(LT P Q E X)) → False := by
      intro h28
      have h36 : LT E X P Q := by
        have hf : (¬(LT E X P Q)) → False := by
          intro h30
          have h31 : EE P Q E X := «lemma:trichotomy1» P Q E X h28 h30 h2 h25
          have h32 : EE E X P Q := «lemma:congruencesymmetric» P Q E X h31
          have h33 : ON X J := ⟨P, Q, E, h1, h32, h2⟩
          have h34 : CO C X B := («lemma:collinearorder» B C X h6).2.1
          have h35 : B = C := «lemma:nothreeoncircle» J E P Q X B C h1 h2 h33 h3 h4 h34 h7 h8
          exact h5 h35
        exact Classical.byContradiction hf
      have h38 : (X = E) ∨ (LT E X P Q) := Or.inr (h36)
      have h39 : IC X J := ⟨E, P, Q, h1, Or.inr (h36)⟩
      have h40 : BE B X C := «lemma:III.02converse» J E P Q B C X h1 h2 h3 h4 h5 h6 h39
      exact h9 h40
    exact Classical.byContradiction hf
  exact h41

end Euclid
