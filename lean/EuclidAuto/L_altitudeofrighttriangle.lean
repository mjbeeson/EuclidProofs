import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_7
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearright
import EuclidAuto.L_legsmallerhypotenuse
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_trichotomy2
import EuclidAuto.L_tworays
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:altitudeofrighttriangle» (B A C M p : 𝕄) (h1 : RR B A C) (h2 : RR A M p) (h3 : CO B C p) (h4 : CO B C M) :
    BE B M C := by
  have h5 : NC B A C := «lemma:rightangleNC» B A C h1
  have h13 : NE B M := by
    intro h7
    have h8 : RR A B p := by subst h7; exact h2
    have h10 : RR p B A := «lemma:8.2» A B p h8
    have h11 : RR C B A := «lemma:collinearright» p B A C h10 (by bk) (by bk)
    have h12 : ¬(RR C B A) := «lemma:8.7» B A C h1
    exact h12 h11
  have h14 : RR p M A := «lemma:8.2» A M p h2
  have h17 : NC B A C := «lemma:rightangleNC» B A C h1
  have h19 : CO B p M := «lemma:collinear4» C B p M (by bk) (by bk) (by bk)
  have h21 : RR B M A := «lemma:collinearright» p M A B h14 (by bk) h13
  have h25 : CO C p M := «lemma:collinear4» B C p M (by bk) (by bk) (by bk)
  have h27 : RR C A B := «lemma:8.2» B A C h1
  have h34 : NE C M := by
    intro h28
    have h29 : RR A C p := by subst h28; exact h2
    have h31 : RR p C A := «lemma:8.2» A C p h29
    have h32 : RR B C A := «lemma:collinearright» p C A B h31 (by bk) (by bk)
    have h33 : ¬(RR B C A) := «lemma:8.7» C A B h27
    exact h33 h32
  have h35 : RR C M A := «lemma:collinearright» p M A C h14 (by bk) h34
  have h36 : RR A M B := «lemma:8.2» B M A h21
  have h37 : RR A M C := «lemma:8.2» C M A h35
  have h38 : LT M B A B := («lemma:legsmallerhypotenuse» A M B h36).2
  have h39 : LT B A B C := («lemma:legsmallerhypotenuse» B A C h1).1
  have h40 : EE B A A B := «cn:equalityreverse» B A
  have h41 : LT A B B C := «lemma:lessthancongruence2» B A B C A B h39 h40
  have h42 : LT M B B C := «lemma:lessthantransitive» M B A B B C h38 h41
  have h43 : EE M B B M := «cn:equalityreverse» M B
  have h44 : LT B M B C := «lemma:lessthancongruence2» M B B C B M h42 h43
  have h45 : LT M C A C := («lemma:legsmallerhypotenuse» A M C h37).2
  have h46 : EE M C C M := «cn:equalityreverse» M C
  have h47 : LT C M A C := «lemma:lessthancongruence2» M C A C C M h45 h46
  have h48 : LT A C B C := («lemma:legsmallerhypotenuse» B A C h1).2
  have h49 : LT C M B C := «lemma:lessthantransitive» C M A C B C h47 h48
  have h57 : ¬(BE M B C) := by
    intro h50
    have h53 : LT C B C M := ⟨B, (show BE C B M by bk), (show EE C B C B by bk)⟩
    have h54 : EE C B B C := «cn:equalityreverse» C B
    have h55 : LT B C C M := «lemma:lessthancongruence2» C B C M B C h53 h54
    have h56 : ¬(LT C M B C) := «lemma:trichotomy2» B C C M h55
    exact h56 h49
  have h59 : (B = C) ∨ (B = M) ∨ (C = M) ∨ (BE C B M) ∨ (BE B C M) ∨ (BE B M C) := (show CO B C M by bk)
  have h89 : RA B C M := by
    rcases h59 with h61 | h66 | h71 | h76 | h82 | h85
    · have h64 : RA B C M := by
        have hf : (¬(RA B C M)) → False := by
          intro h62
          exact (show NE B C by bk) h61
        exact Classical.byContradiction hf
      exact h64
    · have h69 : RA B C M := by
        have hf : (¬(RA B C M)) → False := by
          intro h67
          exact (show NE B M by bk) h66
        exact Classical.byContradiction hf
      exact h69
    · have h74 : RA B C M := by
        have hf : (¬(RA B C M)) → False := by
          intro h72
          exact (show NE C M by bk) h71
        exact Classical.byContradiction hf
      exact h74
    · have h80 : RA B C M := by
        have hf : (¬(RA B C M)) → False := by
          intro h77
          exact (show ¬(BE M B C) by bk) (show BE M B C by bk)
        exact Classical.byContradiction hf
      exact h80
    · have h83 : RA B C M := «lemma:ray4» B M C (Or.inr (Or.inr (h82))) (by bk)
      exact h83
    · have h86 : RA B M C := «lemma:ray4» B C M (Or.inr (Or.inr (h85))) h13
      have h87 : RA B C M := «lemma:ray5» B M C h86
      exact h87
  have h94 : ¬(BE B C M) := by
    intro h90
    have h92 : LT B C B M := ⟨C, h90, (show EE B C B C by bk)⟩
    have h93 : ¬(LT B M B C) := «lemma:trichotomy2» B C B M h92
    exact h93 h44
  have h124 : RA C B M := by
    rcases h59 with h96 | h101 | h106 | h111 | h114 | h119
    · have h99 : RA C B M := by
        have hf : (¬(RA C B M)) → False := by
          intro h97
          exact (show NE B C by bk) h96
        exact Classical.byContradiction hf
      exact h99
    · have h104 : RA C B M := by
        have hf : (¬(RA C B M)) → False := by
          intro h102
          exact (show NE B M by bk) h101
        exact Classical.byContradiction hf
      exact h104
    · have h109 : RA C B M := by
        have hf : (¬(RA C B M)) → False := by
          intro h107
          exact (show NE C M by bk) h106
        exact Classical.byContradiction hf
      exact h109
    · have h112 : RA C B M := «lemma:ray4» C M B (Or.inr (Or.inr (h111))) (by bk)
      exact h112
    · have h117 : RA C B M := by
        have hf : (¬(RA C B M)) → False := by
          intro h115
          exact (show ¬(BE B C M) by bk) h114
        exact Classical.byContradiction hf
      exact h117
    · have h121 : RA C M B := «lemma:ray4» C B M (Or.inr (Or.inr ((show BE C M B by bk)))) h34
      have h122 : RA C B M := «lemma:ray5» C M B h121
      exact h122
  have h125 : BE B M C := «lemma:tworays» B C M h89 h124
  exact h125

end Euclid
