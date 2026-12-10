import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_7a
import EuclidAuto.L_3_7b
import EuclidAuto.L_collinear4
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_lessthanadditive
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_outerconnectivity
import EuclidAuto.L_ray1
import EuclidAuto.L_ray4
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.L_together
import EuclidAuto.L_trichotomy2
import EuclidAuto.L_tworays
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:together2» (A a C c B b F G M N : 𝕄) (h1 : TG A a C c B b) (h2 : EE F G B b) (h3 : RA F G M) (h4 : EE F M A a) (h5 : RA G F N) (h6 : EE G N C c) :
    RA M F N := by
  obtain ⟨J, h7⟩ := id h1
  have h11 : NE C c := «axiom:nocollapse» a J C c (by bk) (by bk)
  have h21 : NE M N := by
    intro h12
    have h14 : RA F G N := by subst h12; exact h3
    have h15 : RA G F M := by subst h12; exact h5
    have h16 : BE F M G := «lemma:tworays» F G M h3 h15
    have h17 : EE G M C c := by subst h12; exact h6
    have h19 : LT F G F G := («lemma:together» A a C c B b F M G F G h1 h4 (by bk) h16 h2).1
    have h20 : ¬(LT F G F G) := «lemma:trichotomy2» F G F G h19
    exact h20 h19
  have h22 : NE F M := «lemma:raystrict» F G M h3
  obtain ⟨D, h24⟩ := «lemma:extension» M F M F (by bk) (by bk)
  have h27 : (BE F M G) ∨ (G = M) ∨ (BE F G M) := «lemma:ray1» F G M (by bk)
  have h43 : BE G F D := by
    rcases h27 with h29 | h34 | h38
    · have h32 : BE G F D := «lemma:3.7a» G M F D (by bk) (by bk)
      exact h32
    · have h36 : BE G F D := by have hr := (show BE M F D by bk); subst h34; exact hr
      exact h36
    · have h41 : BE G F D := «lemma:3.6a» M G F D (by bk) (by bk)
      exact h41
  have h97 : ¬(BE F M N) := by
    intro h46
    obtain ⟨P, h49⟩ := «lemma:extension» F M C c (by bk) (by bk)
    have h54 : LT F G F P := («lemma:together» A a C c B b F M P F G h1 (by bk) (by bk) (by bk) (by bk)).1
    have h57 : EE M P N G := «lemma:congruencetransitive» M P C c N G (by bk) (by bk)
    have h59 : LT F M F N := ⟨M, h46, (show EE F M F M by bk)⟩
    have h67 : ¬(BE F N G) := by
      intro h62
      have h63 : LT F P F G := «lemma:lessthanadditive» F M F N P G h59 (by bk) h62 (by bk)
      have h65 : LT F G F G := «lemma:lessthantransitive» F G F P F G (by bk) h63
      have h66 : ¬(LT F G F G) := «lemma:trichotomy2» F G F G h65
      exact h66 h65
    have h70 : ¬(BE G N F) := by
      intro h68
      exact h67 (show BE F N G by bk)
    have h73 : (BE G N F) ∨ (F = N) ∨ (BE G F N) := «lemma:ray1» G F N (by bk)
    have h74 : (F = N) ∨ (BE G F N) := Or.elim h73 (fun h => False.elim (h70 h)) (fun h => Or.elim h (fun h => Or.inl h) (fun h => (fun h => Or.inr (h)) h))
    have h78 : BE G F N := by
      have hf : (¬(BE G F N)) → False := by
        intro h76
        exact Or.elim h74 (fun h => ((show (NE F N) ∧ (¬(BE G F N)) by bk).1) h) (fun h => (fun h => ((show (NE F N) ∧ (¬(BE G F N)) by bk).2) h) h)
      exact Classical.byContradiction hf
    have h93 : BE N F M := by
      have hf : (¬(BE N F M)) → False := by
        intro h82
        have h86 : ¬(BE F M G) := by
          intro h83
          have h85 : BE N F M := «axiom:innertransitivity» N F G M (by bk) h83
          exact h82 h85
        have h90 : ¬(BE F G M) := by
          intro h87
          have h89 : BE N F M := «lemma:3.7b» N F G M (by bk) h87
          exact h82 h89
        have h91 : G = M := «lemma:outerconnectivity» D F G M (by bk) (by bk) h90 h86
        have h92 : BE N F M := by have hr := (show BE N F G by bk); subst h91; exact hr
        exact h82 h92
      exact Classical.byContradiction hf
    have h95 : BE N F N := «lemma:3.7b» N F M N h93 (by bk)
    have h96 : ¬(BE N F N) := «axiom:betweennessidentity» N F
    exact h96 h95
  have h98 : CO G F N := «lemma:rayimpliescollinear» G F N h5
  have h99 : CO F G M := «lemma:rayimpliescollinear» F G M (by bk)
  have h103 : CO F N M := «lemma:collinear4» G F N M h98 (by bk) (by bk)
  have h105 : (M = F) ∨ (M = N) ∨ (F = N) ∨ (BE F M N) ∨ (BE M F N) ∨ (BE M N F) := (show CO M F N by bk)
  have h132 : RA M F N := by
    rcases h105 with h107 | h112 | h117 | h121 | h126 | h129
    · have h110 : RA M F N := by
        have hf : (¬(RA M F N)) → False := by
          intro h108
          exact (show NE M F by bk) h107
        exact Classical.byContradiction hf
      exact h110
    · have h115 : RA M F N := by
        have hf : (¬(RA M F N)) → False := by
          intro h113
          exact (show NE M N by bk) h112
        exact Classical.byContradiction hf
      exact h115
    · have h119 : RA M F N := «lemma:ray4» M N F (Or.inr (Or.inl (show N = F by bk))) (by bk)
      exact h119
    · have h124 : RA M F N := by
        have hf : (¬(RA M F N)) → False := by
          intro h122
          exact (show ¬(BE F M N) by bk) h121
        exact Classical.byContradiction hf
      exact h124
    · have h127 : RA M F N := «lemma:ray4» M N F (Or.inr (Or.inr (h126))) (by bk)
      exact h127
    · have h130 : RA M F N := «lemma:ray4» M N F (Or.inl h129) (by bk)
      exact h130
  exact h132

end Euclid
