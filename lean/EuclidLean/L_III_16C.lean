import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_insidecircle
import EuclidLean.L_insidenoton
import EuclidLean.L_legsmallerhypotenuse
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_lessthantransitive
import EuclidLean.L_rightangleNC
import EuclidLean.L_trichotomy2

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.16C» (J G P Q B E F : 𝕄) (h1 : CI J G P Q) (h2 : ON B J) (h3 : BE E B F) (h4 : RR E B G) :
    TA E F J B := by
  have h5 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h2
  have h6 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h2
  have h7 : NE P Q := «axiom:nocollapse» G B P Q h6 h5
  have h8 : EE P Q G B := «lemma:congruencesymmetric» G B P Q h5
  have h9 : CO E B F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h10 : CO E F B := («lemma:collinearorder» E B F h9).2.2.2.1
  have h11 : CO F E B := («lemma:collinearorder» E F B h10).1
  have h12 : NE E F := («lemma:betweennotequal» E B F h3).2.2
  have h13 : NE F E := «lemma:inequalitysymmetric» E F h12
  have h57 : ¬(LC E F J) := by
    intro h14
    obtain ⟨c, p, q, x, y, z, h15⟩ := id h14
    have h16 : CO E F x := h15.2.1
    have h17 : CA x y J z := h15.2.2.2.2
    obtain ⟨u, v, w, h18⟩ := id h17
    have h19 : IC x J := h18.2.2.2.1
    have h56 : ¬(LC E F J) := by
      have hor : (x = B) ∨ (NE x B) := Classical.byCases (fun h : x = B => Or.inl h) (fun h => Or.inr h)
      rcases hor with h21 | h29
      · have h27 : ¬(LC E F J) := by
          intro h22
          have h23 : B = x := «lemma:equalitysymmetric» x B h21
          have h24 : IC B J := by subst h21; exact h19
          have h25 : ¬(ON B J) := «lemma:insidenoton» J G P Q B h1 h24 h7
          have h26 : ON B J := h2
          exact h25 h26
        exact h27
      · have h30 : CO F E x := («lemma:collinearorder» E F x h16).1
        have h31 : CO E B x := «lemma:collinear4» F E B x h11 h30 h13
        have h32 : RR x B G := «lemma:collinearright» E B G x h4 h31 h29
        have h33 : LT B G x G := («lemma:legsmallerhypotenuse» x B G h32).2
        have h34 : (x = G) ∨ (LT G x P Q) := «lemma:insidecircle» J G P Q x h1 h7 h19
        have h54 : ¬(LC E F J) := by
          rcases h34 with h36 | h43
          · have h41 : ¬(LC E F J) := by
              intro h37
              have h38 : NC x B G := «lemma:rightangleNC» x B G h32
              have h39 : NE x G := («lemma:NCdistinct» x B G h38).2.2.1
              have h40 : x = G := h36
              exact h39 h40
            exact h41
          · have h52 : ¬(LC E F J) := by
              intro h44
              have h45 : EE B G G B := «cn:equalityreverse» B G
              have h46 : LT G B x G := «lemma:lessthancongruence2» B G x G G B h33 h45
              have h47 : EE x G G x := «cn:equalityreverse» x G
              have h48 : LT G B G x := «lemma:lessthancongruence» G B x G G x h46 h47
              have h49 : LT G B P Q := «lemma:lessthantransitive» G B G x P Q h48 h43
              have h50 : LT G B G B := «lemma:lessthancongruence» G B P Q G B h49 h8
              have h51 : ¬(LT G B G B) := «lemma:trichotomy2» G B G B h50
              exact h51 h50
            exact h52
        exact h54
    exact h56 h14
  have h58 : F = F := «cn:equalityreflexive» F
  have h59 : CO E F F := Or.inr (Or.inr (Or.inl h58))
  have h60 : TA E F J B := ⟨G, P, Q, F, h1, h2, h3, h57, h59, h12⟩
  exact h60

end Euclid
