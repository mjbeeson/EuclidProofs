import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_insideoutside
import EuclidAuto.L_layoff
import EuclidAuto.L_layoffunique
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_ray4
import EuclidAuto.L_trichotomy1
import EuclidAuto.PropIII_02
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.1» (J G P Q B C K L : 𝕄) (h1 : CI J G P Q) (h2 : ON B J) (h3 : ON C J) (h4 : BE B G C) (h5 : NE K L) (h6 : ¬(LT B C K L)) :
    ∃ X, (ON X J) ∧ (EE C X K L) := by
  obtain ⟨X, h56⟩ : ∃ X, (ON X J) ∧ (EE C X K L) := by
    have hor : (LT K L B C) ∨ (¬(LT K L B C)) := Classical.byCases (fun h : LT K L B C => Or.inl h) (fun h => Or.inr h)
    rcases hor with h10 | h40
    · have h11 : EE B C C B := «cn:equalityreverse» B C
      have h12 : LT K L C B := «lemma:lessthancongruence» K L B C C B h10 h11
      obtain ⟨E, h13⟩ := id h12
      obtain ⟨H, h17⟩ := «postulate:Euclid3» C E (by bk)
      have h19 : ON E H := ⟨C, E, C, h17, (show EE C E C E by bk), (show NE C E by bk)⟩
      have h20 : IC E J := «proposition:III.02» J G P Q C B E h1 h3 h2 (by bk)
      obtain ⟨F, h21⟩ := «lemma:extension» B C C E (by bk) (by bk)
      have h24 : ON F H := ⟨C, E, C, h17, (show EE C F C E by bk), (show NE C E by bk)⟩
      have h25 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h2
      have h26 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h2
      have h27 : NE P Q := «axiom:nocollapse» G B P Q h25 h26
      have h30 : IC G J := ⟨G, P, Q, h1, Or.inl (show G = G by bk)⟩
      have h31 : BE G C F := «lemma:3.6a» B G C F h4 (by bk)
      have h32 : OC F J := «lemma:insideoutside» J G P Q G C F h1 h27 h30 h3 h31
      obtain ⟨X, h33⟩ := «postulate:circle-circle» J G P Q E F H C C E h1 h20 h32 h17 h19 h24
      have h36 : EE C X C E := «axiom:circle-center-radius» H C C E X h17 (by bk)
      have h37 : EE C X K L := «lemma:congruencetransitive» C X C E K L h36 (by bk)
      exact ⟨X, (show (ON X J) ∧ (EE C X K L) by bk)⟩
    · have h41 : EE B C K L := «lemma:trichotomy1» B C K L h6 h40 (by bk) h5
      obtain ⟨X, h43⟩ := «lemma:layoff» C B C B (by bk) (by bk)
      have h48 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
      have h50 : X = B := «lemma:layoffunique» C B X B (by bk) h48 (by bk)
      have h52 : ON X J := by subst h50; exact h2
      have h53 : EE C X K L := «lemma:congruencetransitive» C X C B K L (by bk) (by bk)
      exact ⟨X, (show (ON X J) ∧ (EE C X K L) by bk)⟩
  exact ⟨X, h56⟩

end Euclid
