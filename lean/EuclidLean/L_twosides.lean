import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_Pasch
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:twosides» (A B P Q : 𝕄) (h1 : NE A B) (h2 : NE P Q) (h3 : NC A B P) (h4 : NC A B Q) :
    (SS P Q A B) ∨ (OS P A B Q) := by
  have h5 : NE B A := «lemma:inequalitysymmetric» A B h1
  have h6 : NE A P := («lemma:NCdistinct» A B P h3).2.2.1
  have h7 : NE B P := («lemma:NCdistinct» A B P h3).2.1
  have h8 : NE P A := «lemma:inequalitysymmetric» A P h6
  have h9 : NE P B := «lemma:inequalitysymmetric» B P h7
  have h10 : A = A := «cn:equalityreflexive» A
  have h11 : B = B := «cn:equalityreflexive» B
  have h12 : P = P := «cn:equalityreflexive» P
  have h13 : CO A B A := Or.inr (Or.inl h10)
  have h14 : CO A B B := Or.inr (Or.inr (Or.inl h11))
  have h15 : NC P A B := («lemma:NCorder» A B P h3).2.2.1
  have h16 : NC B A P := («lemma:NCorder» A B P h3).1
  have h17 : NC P B A := («lemma:NCorder» B A P h16).2.2.1
  have h18 : CO P A P := Or.inr (Or.inl h12)
  have h19 : CO P B P := Or.inr (Or.inl h12)
  have h90 : (SS P Q A B) ∨ (OS P A B Q) := by
    have hor : (NC P A Q) ∨ (CO P A Q) := Classical.byCases (fun h : NC P A Q => Or.inl h) (fun h => Or.inr (co_of_not_nc h))
    rcases hor with h21 | h51
    · obtain ⟨X, h22⟩ := «lemma:extension» P A P A h8 h8
      have h23 : BE P A X := h22.1
      have h24 : NE P X := («lemma:betweennotequal» P A X h23).2.2
      have h25 : CO P A X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23))))
      have h26 : NC P X Q := «lemma:NChelper» P A Q P X h21 h18 h25 h24
      have h27 : NC Q P X := («lemma:NCorder» P X Q h26).2.2.1
      have h28 : TR Q P X := h27
      have h29 : NC P X B := «lemma:NChelper» P A B P X h15 h18 h25 h24
      obtain ⟨Y, h30⟩ := «lemma:Pasch» Q P X A B h28 h23 h29
      have h31 : CO A B Y := h30.1
      have h32 : (BE Q Y P) ∨ (BE Q Y X) ∨ (Y = Q) := h30.2
      have h49 : (SS P Q A B) ∨ (OS P A B Q) := by
        rcases h32 with h34 | h39 | h43
        · have h35 : BE P Y Q := «axiom:betweennesssymmetry» Q Y P h34
          have h36 : OS P A B Q := ⟨Y, h35, h31, h3⟩
          have h37 : (SS P Q A B) ∨ (OS P A B Q) := Or.inr (h36)
          exact h37
        · have h40 : SS P Q A B := ⟨X, A, Y, h13, h31, h23, h39, h3, h4⟩
          have h41 : (SS P Q A B) ∨ (OS P A B Q) := Or.inl h40
          exact h41
        · have h47 : (SS P Q A B) ∨ (OS P A B Q) := by
            have hf : (¬((SS P Q A B) ∨ (OS P A B Q))) → False := by
              intro h44
              have h45 : CO A B Q := by subst h43; exact h31
              have h46 : NC A B Q := h4
              exact nc_co_false h46 h45
            exact Classical.byContradiction hf
          exact h47
      exact h49
    · have h59 : NC P B Q := by
        have hf : (CO P B Q) → False := by
          intro h52
          have h53 : CO P Q A := («lemma:collinearorder» P A Q h51).2.2.2.1
          have h54 : CO P Q B := («lemma:collinearorder» P B Q h52).2.2.2.1
          have h55 : P = P := «cn:equalityreflexive» P
          have h56 : CO P Q P := Or.inr (Or.inl h55)
          have h57 : CO A B P := «lemma:collinear5» P Q A B P h2 h53 h54 h56
          have h58 : NC A B P := h3
          exact nc_co_false h58 h57
        exact nc_of_not_co hf
      obtain ⟨X, h60⟩ := «lemma:extension» P B P B h9 h9
      have h61 : BE P B X := h60.1
      have h62 : NE P X := («lemma:betweennotequal» P B X h61).2.2
      have h63 : CO P B X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h61))))
      have h64 : NC P X Q := «lemma:NChelper» P B Q P X h59 h19 h63 h62
      have h65 : NC Q P X := («lemma:NCorder» P X Q h64).2.2.1
      have h66 : TR Q P X := h65
      have h67 : NC P X A := «lemma:NChelper» P B A P X h17 h19 h63 h62
      obtain ⟨Y, h68⟩ := «lemma:Pasch» Q P X B A h66 h61 h67
      have h69 : CO B A Y := h68.1
      have h70 : CO A B Y := («lemma:collinearorder» B A Y h69).1
      have h71 : (BE Q Y P) ∨ (BE Q Y X) ∨ (Y = Q) := h68.2
      have h88 : (SS P Q A B) ∨ (OS P A B Q) := by
        rcases h71 with h73 | h78 | h82
        · have h74 : BE P Y Q := «axiom:betweennesssymmetry» Q Y P h73
          have h75 : OS P A B Q := ⟨Y, h74, h70, h3⟩
          have h76 : (SS P Q A B) ∨ (OS P A B Q) := Or.inr (h75)
          exact h76
        · have h79 : SS P Q A B := ⟨X, B, Y, h14, h70, h61, h78, h3, h4⟩
          have h80 : (SS P Q A B) ∨ (OS P A B Q) := Or.inl h79
          exact h80
        · have h86 : (SS P Q A B) ∨ (OS P A B Q) := by
            have hf : (¬((SS P Q A B) ∨ (OS P A B Q))) → False := by
              intro h83
              have h84 : CO A B Q := by subst h82; exact h70
              have h85 : NC A B Q := h4
              exact nc_co_false h85 h84
            exact Classical.byContradiction hf
          exact h86
      exact h88
  exact h90

end Euclid
