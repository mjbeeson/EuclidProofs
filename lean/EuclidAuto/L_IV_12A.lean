import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_7
import EuclidAuto.L_III_31A
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_equaltorightisright
import EuclidAuto.L_erectedperpendicularunique3
import EuclidAuto.L_insidenoton
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_trichotomy2
import EuclidAuto.Prop05
import EuclidAuto.Prop10
import EuclidAuto.PropIII_02
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:IV.12A» (J K P Q A B C : 𝕄) (h1 : CI J K P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : EE B A B C) (h6 : NC A B C) :
    (OS A K B C) ∧ (NC A K B) := by
  have h7 : EE K A P Q := «axiom:circle-center-radius» J K P Q A h1 h2
  have h8 : EE K B P Q := «axiom:circle-center-radius» J K P Q B h1 h3
  have h9 : EE K C P Q := «axiom:circle-center-radius» J K P Q C h1 h4
  have h10 : NE K A := «lemma:centernotoncircle» J K P Q A h1 h2
  have h11 : NE K B := «lemma:centernotoncircle» J K P Q B h1 h3
  have h12 : NE P Q := «axiom:nocollapse» K B P Q h11 h8
  have h14 : EE K A K B := «lemma:congruencetransitive» K A P Q K B h7 (by bk)
  have h16 : EE K A K C := «lemma:congruencetransitive» K A P Q K C h7 (by bk)
  obtain ⟨M, h19⟩ := «proposition:10» A C (by bk)
  have h22 : IC M J := «proposition:III.02» J K P Q A C M h1 h2 h4 (by bk)
  have h23 : ¬(ON M J) := «lemma:insidenoton» J K P Q M h1 h22 h12
  have h28 : ¬(M = B) := by
    intro h24
    have h26 : ON M J := by subst h24; exact h3
    exact (show ¬(ON M J) by bk) h26
  have h29 : NE M B := h28
  have h32 : RR A M B := ⟨C, (show BE A M C by bk), (show EE A M C M by bk), (show EE A B C B by bk), h29⟩
  have h45 : CO K B M := by
    have hf : (¬(CO K B M)) → False := by
      intro h34
      have h39 : ¬(M = K) := by
        intro h35
        have h37 : CO K B M := Or.inr (Or.inl (show K = M by bk))
        exact (show ¬(CO K B M) by bk) h37
      have h40 : NE M K := h39
      have h41 : RR A M K := ⟨C, (show BE A M C by bk), (show EE A M C M by bk), (show EE A K C K by bk), h40⟩
      have h42 : CO M B K := «lemma:erectedperpendicularunique3» A M B K h32 h41
      exact (show ¬(CO K B M) by bk) (show CO K B M by bk)
    exact Classical.byContradiction hf
  have h54 : ¬(BE A B K) := by
    intro h48
    have h51 : LT K B K A := ⟨B, (show BE K B A by bk), (show EE K B K B by bk)⟩
    have h52 : LT K B K B := «lemma:lessthancongruence» K B K A K B h51 h14
    have h53 : ¬(LT K B K B) := «lemma:trichotomy2» K B K B h52
    exact h53 h52
  have h60 : ¬(BE K A B) := by
    intro h55
    have h57 : LT K A K B := ⟨A, h55, (show EE K A K A by bk)⟩
    have h58 : LT K A K A := «lemma:lessthancongruence» K A K B K A h57 (by bk)
    have h59 : ¬(LT K A K A) := «lemma:trichotomy2» K A K A h58
    exact h59 h58
  have h73 : ¬(BE A K B) := by
    intro h61
    have h64 : RR A C B := «lemma:III.31A» J K P Q C A B h1 h4 h2 h3 h61 (by bk) (by bk)
    have h65 : RR B C A := «lemma:8.2» A C B h64
    have h67 : TR B A C := (show NC B A C by bk)
    have h68 : IS B A C := ⟨h67, h5⟩
    have h69 : EA B A C B C A := «proposition:05» B A C h68
    have h70 : RR B A C := «lemma:equaltorightisright» B C A B A C h65 h69
    have h71 : RR C A B := «lemma:8.2» B A C h70
    have h72 : ¬(RR B C A) := «lemma:8.7» C A B h71
    exact h72 h65
  have h74 : NC A K B := ⟨(show NE A K by bk), (show NE A B by bk), h11, h73, h54, h60⟩
  have h76 : OS A K B C := ⟨M, (show BE A M C by bk), h45, (show NC K B A by bk)⟩
  exact (show (OS A K B C) ∧ (NC A K B) by bk)

end Euclid
