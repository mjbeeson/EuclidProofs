import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:9.5b» (P A B C R Q : 𝕄) (h1 : OS P A B C) (h2 : BE R Q P) (h3 : NC C P R) (h4 : CO A B R) :
    OS Q A B C := by
  obtain ⟨S, h5⟩ := id h1
  have h6 : BE P S C := h5.1
  have h7 : NC A B P := h5.2.2
  have h8 : BE C S P := «axiom:betweennesssymmetry» P S C h6
  obtain ⟨F, h9⟩ := «postulate:Pasch-inner» C S P R Q h8 h2 h3
  have h10 : BE C F Q := h9.1
  have h11 : BE R F S := h9.2
  have h12 : CO R S F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h11)))))
  have h15 : NE A B := by
    intro h13
    have h14 : CO A B P := Or.inl h13
    exact nc_co_false h7 h14
  have h16 : NE B A := «lemma:inequalitysymmetric» A B h15
  have h17 : CO A B R := h4
  have h18 : CO A B S := h5.2.1
  have h19 : CO B R S := «lemma:collinear4» A B R S h17 h18 h15
  have h20 : CO R S B := («lemma:collinearorder» B R S h19).2.1
  have h21 : NE R S := («lemma:betweennotequal» R F S h11).2.2
  have h22 : CO S F B := «lemma:collinear4» R S F B h12 h20 h21
  have h23 : CO S B A := («lemma:collinearorder» A B S h18).2.2.2.2
  have h24 : CO S B F := («lemma:collinearorder» S F B h22).2.2.2.1
  have h42 : CO A B F := by
    have hor : (S = B) ∨ (NE S B) := Classical.byCases (fun h : S = B => Or.inl h) (fun h => Or.inr h)
    rcases hor with h26 | h38
    · have h27 : CO R S F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h11)))))
      have h28 : CO R B F := by subst h26; exact h12
      have h29 : CO R B A := («lemma:collinearorder» A B R h17).2.2.2.2
      have h34 : NE R B := by
        intro h30
        have h31 : BE R F S := h9.2
        have h32 : NE R S := («lemma:betweennotequal» R F S h31).2.2
        have h33 : NE R B := by subst h26; exact h21
        exact h33 h30
      have h35 : CO B F A := «lemma:collinear4» R B F A h28 h29 h34
      have h36 : CO A B F := («lemma:collinearorder» B F A h35).2.2.1
      exact h36
    · have h39 : CO B A F := «lemma:collinear4» S B A F h23 h24 h38
      have h40 : CO A B F := («lemma:collinearorder» B A F h39).1
      exact h40
  have h82 : NC A B Q := by
    have hf : (CO A B Q) → False := by
      intro h43
      have h44 : CO A B R := h4
      have h45 : CO B Q R := «lemma:collinear4» A B Q R h43 h44 h15
      have h46 : CO B R Q := («lemma:collinearorder» B Q R h45).2.2.2.1
      have h47 : CO A B R := h4
      have h48 : CO A B F := h42
      have h49 : CO B R F := «lemma:collinear4» A B R F h47 h48 h15
      have h67 : CO R Q F := by
        have hor : (B = R) ∨ (NE B R) := Classical.byCases (fun h : B = R => Or.inl h) (fun h => Or.inr h)
        rcases hor with h51 | h64
        · have h54 : NE A R := by
            intro h52
            have h53 : A = B := by subst h51; exact h52
            exact h15 h53
          have h55 : CO B A R := («lemma:collinearorder» A B R h47).1
          have h56 : CO B A F := («lemma:collinearorder» A B F h48).1
          have h57 : CO A R F := «lemma:collinear4» B A R F h55 h56 h16
          have h58 : CO B A Q := («lemma:collinearorder» A B Q h43).1
          have h59 : CO B A R := («lemma:collinearorder» A B R h47).1
          have h60 : CO A R Q := «lemma:collinear4» B A R Q h59 h58 h16
          have h61 : CO R F Q := «lemma:collinear4» A R F Q h57 h60 h54
          have h62 : CO R Q F := («lemma:collinearorder» R F Q h61).2.2.2.1
          exact h62
        · have h65 : CO R Q F := «lemma:collinear4» B R Q F h46 h49 h64
          exact h65
      have h68 : CO F Q R := («lemma:collinearorder» R Q F h67).2.2.2.2
      have h69 : CO C F Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
      have h70 : CO F Q C := («lemma:collinearorder» C F Q h69).2.1
      have h71 : NE F Q := («lemma:betweennotequal» C F Q h10).1
      have h72 : CO Q R C := «lemma:collinear4» F Q R C h68 h70 h71
      have h73 : CO R Q C := («lemma:collinearorder» Q R C h72).1
      have h74 : CO R Q P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      have h75 : CO Q R C := («lemma:collinearorder» R Q C h73).1
      have h76 : CO Q R P := («lemma:collinearorder» R Q P h74).1
      have h77 : NE R Q := («lemma:betweennotequal» R Q P h2).2.1
      have h78 : NE Q R := «lemma:inequalitysymmetric» R Q h77
      have h79 : CO R C P := «lemma:collinear4» Q R C P h75 h76 h78
      have h80 : CO C P R := («lemma:collinearorder» R C P h79).2.1
      have h81 : NC C P R := h3
      exact nc_co_false h81 h80
    exact nc_of_not_co hf
  have h83 : BE Q F C := «axiom:betweennesssymmetry» C F Q h10
  have h84 : (BE Q F C) ∧ (CO A B F) ∧ (NC A B Q) := ⟨h83, h42, h82⟩
  have h85 : OS Q A B C := ⟨F, h83, h42, h82⟩
  exact h85

end Euclid
