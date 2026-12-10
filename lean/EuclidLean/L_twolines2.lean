import EuclidLean.Basic
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:twolines2» (A B C D P Q : 𝕄) (h1 : NE A B) (h2 : NE C D) (h3 : CO P A B) (h4 : CO P C D) (h5 : CO Q A B) (h6 : CO Q C D) (h7 : ¬((CO A C D) ∧ (CO B C D))) :
    P = Q := by
  have h8 : NE B A := «lemma:inequalitysymmetric» A B h1
  have h9 : NE D C := «lemma:inequalitysymmetric» C D h2
  have h59 : P = Q := by
    have hf : (NE P Q) → False := by
      intro h10
      have h11 : CO D C P := («lemma:collinearorder» P C D h4).2.2.2.2
      have h12 : CO D C Q := («lemma:collinearorder» Q C D h6).2.2.2.2
      have h13 : CO C P Q := «lemma:collinear4» D C P Q h11 h12 h9
      have h14 : CO A B P := («lemma:collinearorder» P A B h3).2.1
      have h15 : CO A B Q := («lemma:collinearorder» Q A B h5).2.1
      have h16 : CO B P Q := «lemma:collinear4» A B P Q h14 h15 h1
      have h17 : CO P Q B := («lemma:collinearorder» B P Q h16).2.1
      have h18 : CO C P Q := h13
      have h19 : CO P Q C := («lemma:collinearorder» C P Q h18).2.1
      have h20 : CO Q C B := «lemma:collinear4» P Q C B h19 h17 h10
      have h21 : CO Q C D := («lemma:collinearorder» D C Q h12).2.2.2.2
      have h42 : NE Q C := by
        intro h22
        have h23 : CO C P D := («lemma:collinearorder» P C D h4).1
        have h24 : CO Q P B := («lemma:collinearorder» P Q B h17).1
        have h25 : CO B A Q := («lemma:collinearorder» A B Q h15).1
        have h26 : CO B A P := («lemma:collinearorder» A B P h14).1
        have h27 : CO A Q P := «lemma:collinear4» B A Q P h25 h26 h8
        have h28 : CO Q P A := («lemma:collinearorder» A Q P h27).2.1
        have h29 : CO C P B := by subst h22; exact h24
        have h30 : CO C P A := by subst h22; exact h28
        have h31 : CO P C A := («lemma:collinearorder» C P A h30).1
        have h32 : CO P C B := («lemma:collinearorder» C P B h29).1
        have h33 : CO P C D := («lemma:collinearorder» C P D h23).1
        have h36 : NE P C := by
          intro h34
          have h35 : P = Q := by subst h22; exact h34
          exact h10 h35
        have h37 : CO C D A := «lemma:collinear4» P C D A h33 h31 h36
        have h38 : CO C D B := «lemma:collinear4» P C D B h33 h32 h36
        have h39 : CO A C D := («lemma:collinearorder» C D A h37).2.2.1
        have h40 : CO B C D := («lemma:collinearorder» C D B h38).2.2.1
        have h41 : (CO A C D) ∧ (CO B C D) := ⟨h39, h40⟩
        exact h7 h41
      have h43 : CO C B D := «lemma:collinear4» Q C B D h20 h21 h42
      have h44 : CO B C D := («lemma:collinearorder» C B D h43).1
      have h47 : NE B A := by
        intro h45
        have h46 : A = B := «lemma:equalitysymmetric» B A h45
        exact h1 h46
      have h48 : CO B A P := («lemma:collinearorder» A B P h14).1
      have h49 : CO B A Q := («lemma:collinearorder» A B Q h15).1
      have h50 : CO A P Q := «lemma:collinear4» B A P Q h48 h49 h47
      have h51 : CO P Q A := («lemma:collinearorder» A P Q h50).2.1
      have h52 : CO C P Q := h13
      have h53 : CO P Q C := («lemma:collinearorder» C P Q h52).2.1
      have h54 : CO Q C A := «lemma:collinear4» P Q C A h53 h51 h10
      have h55 : CO Q C D := («lemma:collinearorder» D C Q h12).2.2.2.2
      have h56 : CO C A D := «lemma:collinear4» Q C A D h54 h55 h42
      have h57 : CO A C D := («lemma:collinearorder» C A D h56).1
      have h58 : (CO A C D) ∧ (CO B C D) := ⟨h57, h44⟩
      exact h7 h58
    exact Classical.byContradiction hf
  exact h59

end Euclid
