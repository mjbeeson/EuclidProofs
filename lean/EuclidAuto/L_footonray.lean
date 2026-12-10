import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_Euclid4
import EuclidAuto.L_acuteplusacute
import EuclidAuto.L_angleorderNC
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_anglesofrightareacute
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearright
import EuclidAuto.L_fivehelper
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.Prop13
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:footonray» (G A M L : 𝕄) (h1 : PA G A M L A) (h2 : AC G M L) :
    RA M L A := by
  obtain ⟨x, h3⟩ := id h1
  have h7 : NC x A G := «lemma:rightangleNC» x A G (by bk)
  obtain ⟨s, t, u, h9⟩ := id h2
  have h12 : NC G M L := («lemma:angleorderNC» G M L s t u (by bk)).1
  have h17 : CO M L M := Or.inr (Or.inl (show M = M by bk))
  have h19 : CO M L L := Or.inr (Or.inr (Or.inl (show L = L by bk)))
  have h20 : CO x A M := «lemma:collinear5» M L x A M (by bk) (by bk) (by bk) h17
  have h21 : CO x A L := «lemma:collinear5» M L x A L (by bk) (by bk) (by bk) h19
  have h22 : (M = L) ∨ (M = A) ∨ (L = A) ∨ (BE L M A) ∨ (BE M L A) ∨ (BE M A L) := (show CO M L A by bk)
  have h72 : RA M L A := by
    rcases h22 with h24 | h29 | h45 | h50 | h64 | h68
    · have h27 : RA M L A := by
        have hf : (¬(RA M L A)) → False := by
          intro h25
          exact (show NE M L by bk) h24
        exact Classical.byContradiction hf
      exact h27
    · have h43 : RA M L A := by
        have hf : (¬(RA M L A)) → False := by
          intro h30
          have h32 : RR x M G := by have hr := (show RR x A G by bk); subst h29; exact hr
          have h33 : CO x M L := by subst h29; exact h21
          have h35 : RR L M G := «lemma:collinearright» x M G L h32 h33 (by bk)
          have h36 : RR G M L := «lemma:8.2» L M G h35
          obtain ⟨g, h, i, h37⟩ := id h2
          have h40 : EA G M L g h i := «lemma:Euclid4» G M L g h i h36 (by bk)
          have h41 : AO G M L G M L := «lemma:angleorderrespectscongruence» G M L g h i G M L (by bk) h40
          have h42 : ¬(AO G M L G M L) := «lemma:angletrichotomy» G M L G M L h41
          exact h42 h41
        exact Classical.byContradiction hf
      exact h43
    · have h48 : RA M L A := «lemma:ray4» M A L (Or.inr (Or.inl (show A = L by bk))) (by bk)
      exact h48
    · have h62 : RA M L A := by
        have hf : (¬(RA M L A)) → False := by
          intro h51
          have h54 : RR M A G := «lemma:collinearright» x A G M (by bk) h20 (by bk)
          have h55 : AC A M G := («lemma:anglesofrightareacute» M A G h54).1
          have h56 : NC M A G := «lemma:rightangleNC» M A G h54
          have h58 : RT A M G G M L := «proposition:13» L M A G h50 (by bk)
          obtain ⟨g, h, i, h59⟩ := «lemma:acuteplusacute» A M G G M L h55 h2
          have h60 : AO G M L G M L := «lemma:fivehelper» A M G G M L g h i G M L h59 h58
          have h61 : ¬(AO G M L G M L) := «lemma:angletrichotomy» G M L G M L h60
          exact h61 h60
        exact Classical.byContradiction hf
      exact h62
    · have h66 : RA M L A := «lemma:ray4» M A L (Or.inr (Or.inr (h64))) (by bk)
      exact h66
    · have h70 : RA M L A := «lemma:ray4» M A L (Or.inl h68) (by bk)
      exact h70
  exact h72

end Euclid
