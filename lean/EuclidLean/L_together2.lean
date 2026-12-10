import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_7a
import EuclidLean.L_3_7b
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthanadditive
import EuclidLean.L_lessthantransitive
import EuclidLean.L_outerconnectivity
import EuclidLean.L_ray1
import EuclidLean.L_ray4
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.L_together
import EuclidLean.L_trichotomy2
import EuclidLean.L_tworays

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:together2» (A a C c B b F G M N : 𝕄) (h1 : TG A a C c B b) (h2 : EE F G B b) (h3 : RA F G M) (h4 : EE F M A a) (h5 : RA G F N) (h6 : EE G N C c) :
    RA M F N := by
  obtain ⟨J, h7⟩ := id h1
  have h8 : BE A a J := h7.1
  have h9 : EE a J C c := h7.2.1
  have h10 : NE a J := («lemma:betweennotequal» A a J h8).1
  have h11 : NE C c := «axiom:nocollapse» a J C c h10 h9
  have h21 : NE M N := by
    intro h12
    have h13 : RA G F N := h5
    have h14 : RA F G N := by subst h12; exact h3
    have h15 : RA G F M := by subst h12; exact h5
    have h16 : BE F M G := «lemma:tworays» F G M h3 h15
    have h17 : EE G M C c := by subst h12; exact h6
    have h18 : EE M G C c := («lemma:congruenceflip» G M C c h17).2.1
    have h19 : LT F G F G := («lemma:together» A a C c B b F M G F G h1 h4 h18 h16 h2).1
    have h20 : ¬(LT F G F G) := «lemma:trichotomy2» F G F G h19
    exact h20 h19
  have h22 : NE F M := «lemma:raystrict» F G M h3
  have h23 : NE M F := «lemma:inequalitysymmetric» F M h22
  obtain ⟨D, h24⟩ := «lemma:extension» M F M F h23 h23
  have h25 : BE M F D := h24.1
  have h26 : RA F G M := h3
  have h27 : (BE F M G) ∨ (G = M) ∨ (BE F G M) := «lemma:ray1» F G M h26
  have h43 : BE G F D := by
    rcases h27 with h29 | h34 | h38
    · have h30 : BE G M F := «axiom:betweennesssymmetry» F M G h29
      have h31 : BE M F D := h24.1
      have h32 : BE G F D := «lemma:3.7a» G M F D h30 h31
      exact h32
    · have h35 : BE M F D := h24.1
      have h36 : BE G F D := by subst h34; exact h25
      exact h36
    · have h39 : BE M G F := «axiom:betweennesssymmetry» F G M h38
      have h40 : BE M F D := h24.1
      have h41 : BE G F D := «lemma:3.6a» M G F D h39 h40
      exact h41
  have h44 : BE D F M := «axiom:betweennesssymmetry» M F D h25
  have h45 : BE D F G := «axiom:betweennesssymmetry» G F D h43
  have h97 : ¬(BE F M N) := by
    intro h46
    have h47 : NE F M := («lemma:betweennotequal» D F M h44).1
    have h48 : NE C c := h11
    obtain ⟨P, h49⟩ := «lemma:extension» F M C c h47 h48
    have h50 : BE F M P := h49.1
    have h51 : EE F M A a := h4
    have h52 : EE M P C c := h49.2
    have h53 : EE F G B b := h2
    have h54 : LT F G F P := («lemma:together» A a C c B b F M P F G h1 h51 h52 h50 h53).1
    have h55 : EE C c G N := «lemma:congruencesymmetric» G N C c h6
    have h56 : EE C c N G := («lemma:congruenceflip» C c G N h55).2.2
    have h57 : EE M P N G := «lemma:congruencetransitive» M P C c N G h52 h56
    have h58 : EE F M F M := «cn:congruencereflexive» F M
    have h59 : LT F M F N := ⟨M, h46, h58⟩
    have h60 : BE F M P := h49.1
    have h61 : EE M P N G := h57
    have h67 : ¬(BE F N G) := by
      intro h62
      have h63 : LT F P F G := «lemma:lessthanadditive» F M F N P G h59 h60 h62 h61
      have h64 : LT F G F P := h54
      have h65 : LT F G F G := «lemma:lessthantransitive» F G F P F G h64 h63
      have h66 : ¬(LT F G F G) := «lemma:trichotomy2» F G F G h65
      exact h66 h65
    have h70 : ¬(BE G N F) := by
      intro h68
      have h69 : BE F N G := «axiom:betweennesssymmetry» G N F h68
      exact h67 h69
    have h71 : BE F M N := h46
    have h72 : RA G F N := h5
    have h73 : (BE G N F) ∨ (F = N) ∨ (BE G F N) := «lemma:ray1» G F N h72
    have h74 : (F = N) ∨ (BE G F N) := Or.elim h73 (fun h => False.elim (h70 h)) (fun h => Or.elim h (fun h => Or.inl h) (fun h => (fun h => Or.inr (h)) h))
    have h75 : NE F N := («lemma:betweennotequal» F M N h71).2.2
    have h78 : BE G F N := by
      have hf : (¬(BE G F N)) → False := by
        intro h76
        have h77 : (NE F N) ∧ (¬(BE G F N)) := ⟨h75, h76⟩
        exact Or.elim h74 (fun h => h77.1 h) (fun h => (fun h => h77.2 h) h)
      exact Classical.byContradiction hf
    have h79 : BE N F G := «axiom:betweennesssymmetry» G F N h78
    have h80 : BE D F M := h44
    have h81 : BE D F G := h45
    have h93 : BE N F M := by
      have hf : (¬(BE N F M)) → False := by
        intro h82
        have h86 : ¬(BE F M G) := by
          intro h83
          have h84 : BE N F G := h79
          have h85 : BE N F M := «axiom:innertransitivity» N F G M h84 h83
          exact h82 h85
        have h90 : ¬(BE F G M) := by
          intro h87
          have h88 : BE N F G := h79
          have h89 : BE N F M := «lemma:3.7b» N F G M h88 h87
          exact h82 h89
        have h91 : G = M := «lemma:outerconnectivity» D F G M h81 h80 h90 h86
        have h92 : BE N F M := by subst h91; exact h79
        exact h82 h92
      exact Classical.byContradiction hf
    have h94 : BE F M N := h46
    have h95 : BE N F N := «lemma:3.7b» N F M N h93 h94
    have h96 : ¬(BE N F N) := «axiom:betweennessidentity» N F
    exact h96 h95
  have h98 : CO G F N := «lemma:rayimpliescollinear» G F N h5
  have h99 : CO F G M := «lemma:rayimpliescollinear» F G M h26
  have h100 : CO G F M := («lemma:collinearorder» F G M h99).1
  have h101 : NE F G := («lemma:betweennotequal» D F G h45).1
  have h102 : NE G F := «lemma:inequalitysymmetric» F G h101
  have h103 : CO F N M := «lemma:collinear4» G F N M h98 h100 h102
  have h104 : CO M F N := («lemma:collinearorder» F N M h103).2.2.1
  have h105 : (M = F) ∨ (M = N) ∨ (F = N) ∨ (BE F M N) ∨ (BE M F N) ∨ (BE M N F) := h104
  have h132 : RA M F N := by
    rcases h105 with h107 | h112 | h117 | h121 | h126 | h129
    · have h110 : RA M F N := by
        have hf : (¬(RA M F N)) → False := by
          intro h108
          have h109 : NE M F := h23
          exact h109 h107
        exact Classical.byContradiction hf
      exact h110
    · have h115 : RA M F N := by
        have hf : (¬(RA M F N)) → False := by
          intro h113
          have h114 : NE M N := h21
          exact h114 h112
        exact Classical.byContradiction hf
      exact h115
    · have h118 : N = F := «lemma:equalitysymmetric» F N h117
      have h119 : RA M F N := «lemma:ray4» M N F (Or.inr (Or.inl h118)) h23
      exact h119
    · have h124 : RA M F N := by
        have hf : (¬(RA M F N)) → False := by
          intro h122
          have h123 : ¬(BE F M N) := h97
          exact h123 h121
        exact Classical.byContradiction hf
      exact h124
    · have h127 : RA M F N := «lemma:ray4» M N F (Or.inr (Or.inr (h126))) h23
      exact h127
    · have h130 : RA M F N := «lemma:ray4» M N F (Or.inl h129) h23
      exact h130
  exact h132

end Euclid
