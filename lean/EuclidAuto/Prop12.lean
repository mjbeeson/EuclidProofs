import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_collinear4
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.Prop10
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:12» (A B C : 𝕄) (h1 : NE A B) (h2 : NC A B C) :
    ∃ X, PA C X A B X := by
  have h5 : NE B C := by
    intro h3
    have h4 : CO A B C := Or.inr (Or.inr (Or.inl h3))
    exact nc_co_false h2 h4
  obtain ⟨E, h7⟩ := «lemma:extension» C B C B (by bk) (by bk)
  obtain ⟨F, h11⟩ := «lemma:extension» E C E C (by bk) (by bk)
  have h13 : EE E C C E := «cn:equalityreverse» E C
  have h15 : EE C F C E := «lemma:congruencetransitive» C F E C C E (by bk) h13
  have h18 : BE E B F := «lemma:3.6b» E B C F (by bk) (by bk)
  obtain ⟨K, h19⟩ := «postulate:Euclid3» C E (by bk)
  have h23 : LT C B C E := ⟨B, (show BE C B E by bk), (show EE C B C B by bk)⟩
  have h24 : IC B K := ⟨C, C, E, h19, Or.inr (h23)⟩
  obtain ⟨P, Q, h25⟩ := «postulate:line-circle» K C C E B A h19 h24 h1
  have h30 : CO A B Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B Q by bk)))))
  have h31 : EE C P C E := «axiom:circle-center-radius» K C C E P h19 (by bk)
  have h32 : EE C Q C E := «axiom:circle-center-radius» K C C E Q h19 (by bk)
  have h34 : EE C P C Q := «lemma:congruencetransitive» C P C E C Q h31 (by bk)
  obtain ⟨M, h37⟩ := «proposition:10» P Q (by bk)
  have h41 : CO P M Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P M Q by bk)))))
  have h42 : CO P B Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P B Q by bk)))))
  have h46 : CO Q B M := «lemma:collinear4» P Q B M (by bk) (by bk) (by bk)
  have h50 : CO B M A := «lemma:collinear4» Q B M A h46 (by bk) (by bk)
  have h55 : NE M C := by
    intro h52
    have h54 : CO A B C := by have hr := (show CO A B M by bk); subst h52; exact hr
    exact nc_co_false h2 h54
  have h56 : RR P M C := ⟨Q, (show BE P M Q by bk), (show EE P M Q M by bk), (show EE P C Q C by bk), h55⟩
  have h58 : CO C M M := Or.inr (Or.inr (Or.inl (show M = M by bk)))
  have h62 : PA C M A B M := ⟨P, h58, (show CO A B M by bk), (show CO A B P by bk), h56⟩
  exact ⟨M, h62⟩

end Euclid
