import EuclidAuto.Basic
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearright
import EuclidAuto.L_insidecircle
import EuclidAuto.L_insidenoton
import EuclidAuto.L_legsmallerhypotenuse
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_trichotomy2
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.16C» (J G P Q B E F : 𝕄) (h1 : CI J G P Q) (h2 : ON B J) (h3 : BE E B F) (h4 : RR E B G) :
    TA E F J B := by
  have h5 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h2
  have h6 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h2
  have h7 : NE P Q := «axiom:nocollapse» G B P Q h6 h5
  have h9 : CO E B F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h57 : ¬(LC E F J) := by
    intro h14
    obtain ⟨c, p, q, x, y, z, h15⟩ := id h14
    obtain ⟨u, v, w, h18⟩ := (show CA x y J z by bk)
    have h56 : ¬(LC E F J) := by
      have hor : (x = B) ∨ (NE x B) := Classical.byCases (fun h : x = B => Or.inl h) (fun h => Or.inr h)
      rcases hor with h21 | h29
      · have h27 : ¬(LC E F J) := by
          intro h22
          have h24 : IC B J := by have hr := (show IC x J by bk); subst h21; exact hr
          have h25 : ¬(ON B J) := «lemma:insidenoton» J G P Q B h1 h24 h7
          exact h25 (show ON B J by bk)
        exact h27
      · have h31 : CO E B x := «lemma:collinear4» F E B x (by bk) (by bk) (by bk)
        have h32 : RR x B G := «lemma:collinearright» E B G x h4 h31 h29
        have h33 : LT B G x G := («lemma:legsmallerhypotenuse» x B G h32).2
        have h34 : (x = G) ∨ (LT G x P Q) := «lemma:insidecircle» J G P Q x h1 h7 (by bk)
        have h54 : ¬(LC E F J) := by
          rcases h34 with h36 | h43
          · have h41 : ¬(LC E F J) := by
              intro h37
              have h38 : NC x B G := «lemma:rightangleNC» x B G h32
              exact (show NE x G by bk) (show x = G by bk)
            exact h41
          · have h52 : ¬(LC E F J) := by
              intro h44
              have h45 : EE B G G B := «cn:equalityreverse» B G
              have h46 : LT G B x G := «lemma:lessthancongruence2» B G x G G B h33 h45
              have h47 : EE x G G x := «cn:equalityreverse» x G
              have h48 : LT G B G x := «lemma:lessthancongruence» G B x G G x h46 h47
              have h49 : LT G B P Q := «lemma:lessthantransitive» G B G x P Q h48 h43
              have h50 : LT G B G B := «lemma:lessthancongruence» G B P Q G B h49 (by bk)
              have h51 : ¬(LT G B G B) := «lemma:trichotomy2» G B G B h50
              exact h51 h50
            exact h52
        exact h54
    exact h56 h14
  have h59 : CO E F F := Or.inr (Or.inr (Or.inl (show F = F by bk)))
  have h60 : TA E F J B := ⟨G, P, Q, F, h1, h2, h3, h57, h59, (show NE E F by bk)⟩
  exact h60

end Euclid
