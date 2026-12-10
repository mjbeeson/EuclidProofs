import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_8_2
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearmidpoint
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_legsmallerhypotenuse
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_trichotomy2
import EuclidAuto.Prop11
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:centerunique» (J F P Q G p q : 𝕄) (h1 : CI J F P Q) (h2 : CI J G p q) :
    F = G := by
  have h66 : F = G := by
    have hf : (NE F G) → False := by
      intro h3
      have h6 : IC F J := ⟨F, P, Q, h1, Or.inl (show F = F by bk)⟩
      obtain ⟨B, A, h7⟩ := «postulate:line-circle» J G p q F G h2 h6 (by bk)
      obtain ⟨H, h14⟩ := «proposition:11» A F B (by bk)
      have h15 : NC A F H := «lemma:rightangleNC» A F H h14
      have h18 : IC F J := ⟨F, P, Q, h1, Or.inl (show F = F by bk)⟩
      obtain ⟨C, E, h19⟩ := «postulate:line-circle» J G p q F H h2 h18 (by bk)
      have h25 : EE F C P Q := «axiom:circle-center-radius» J F P Q C h1 (by bk)
      have h26 : EE F E P Q := «axiom:circle-center-radius» J F P Q E h1 (by bk)
      have h28 : EE F C F E := «lemma:congruencetransitive» F C P Q F E h25 (by bk)
      have h31 : EE G C p q := «axiom:circle-center-radius» J G p q C h2 (by bk)
      have h32 : EE G E p q := «axiom:circle-center-radius» J G p q E h2 (by bk)
      have h34 : EE G C G E := «lemma:congruencetransitive» G C p q G E h31 (by bk)
      have h36 : RR C F G := ⟨E, (show BE C F E by bk), (show EE C F E F by bk), (show EE C G E G by bk), h3⟩
      have h37 : RR G F C := «lemma:8.2» C F G h36
      have h38 : LT F C G C := («lemma:legsmallerhypotenuse» G F C h37).2
      have h39 : EE F C P Q := «axiom:circle-center-radius» J F P Q C h1 (by bk)
      have h40 : LT P Q G C := «lemma:lessthancongruence2» F C G C P Q h38 h39
      have h41 : LT P Q p q := «lemma:lessthancongruence» P Q G C p q h40 h31
      have h42 : EE F B P Q := «axiom:circle-center-radius» J F P Q B h1 (by bk)
      have h43 : EE G B p q := «axiom:circle-center-radius» J G p q B h2 (by bk)
      have h46 : EE G A p q := «axiom:circle-center-radius» J G p q A h2 (by bk)
      have h48 : EE B G G A := «lemma:congruencetransitive» B G p q G A (by bk) (by bk)
      have h52 : CO A F G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A F G by bk)))))
      have h54 : CO G B A := «lemma:collinear4» F G B A (by bk) (by bk) h3
      have h57 : MI A G B := («lemma:collinearmidpoint» A B G (by bk) (by bk) (by bk)).2
      have h58 : BE A G B := h57.1
      have h59 : BE F G B := «lemma:3.6a» A F G B (by bk) h58
      have h62 : LT B G B F := ⟨G, (show BE B G F by bk), (show EE B G B G by bk)⟩
      have h63 : LT p q B F := «lemma:lessthancongruence2» B G B F p q h62 (by bk)
      have h64 : LT p q P Q := «lemma:lessthancongruence» p q B F P Q h63 (by bk)
      have h65 : ¬(LT P Q p q) := «lemma:trichotomy2» p q P Q h64
      exact h65 h41
    exact Classical.byContradiction hf
  exact h66

end Euclid
