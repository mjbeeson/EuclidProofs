import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_parallelNC
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:parallelbetween» (H B K M L : 𝕄) (h1 : BE H B K) (h2 : PR M B H L) (h3 : CO L M K) :
    BE L M K := by
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h4'⟩ := id h2
  have h4 : ¬(ME M B H L) := h4'.2.2.2.2.2.2.2.2.1
  have h5 : NC M B H := («lemma:parallelNC» M B H L h2).1
  have h6 : NC M H L := («lemma:parallelNC» M B H L h2).2.1
  have h11 : CO H B K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  have h21 : NE M K := by
    intro h16
    have h17 : CO H B M := by subst h16; exact h11
    have h19 : CO H L H := Or.inr (Or.inl (show H = H by bk))
    have h20 : ME M B H L := ⟨H, (show NE M B by bk), (show NE H L by bk), (show CO M B H by bk), h19⟩
    exact h4 h20
  have h23 : CO M L M := Or.inr (Or.inl (show M = M by bk))
  have h24 : NC M K H := «lemma:NChelper» M L H M K (by bk) h23 (by bk) h21
  have h26 : (L = M) ∨ (L = K) ∨ (M = K) ∨ (BE M L K) ∨ (BE L M K) ∨ (BE L K M) := h3
  have h78 : BE L M K := by
    rcases h26 with h28 | h36 | h44 | h49 | h62 | h65
    · have h34 : BE L M K := by
        have hf : (¬(BE L M K)) → False := by
          intro h29
          have h30 : CO M B M := Or.inr (Or.inl (show M = M by bk))
          have h31 : CO H L L := Or.inr (Or.inr (Or.inl (show L = L by bk)))
          have h32 : CO H L M := by subst h28; exact h31
          have h33 : ME M B H L := ⟨M, (show NE M B by bk), (show NE H L by bk), h30, h32⟩
          exact h4 h33
        exact Classical.byContradiction hf
      exact h34
    · have h42 : BE L M K := by
        have hf : (¬(BE L M K)) → False := by
          intro h37
          have h38 : CO H B L := by subst h36; exact h11
          have h40 : CO M B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
          have h41 : ME M B H L := ⟨B, (show NE M B by bk), (show NE H L by bk), h40, (show CO H L B by bk)⟩
          exact h4 h41
        exact Classical.byContradiction hf
      exact h42
    · have h47 : BE L M K := by
        have hf : (¬(BE L M K)) → False := by
          intro h45
          exact (show NE M K by bk) h44
        exact Classical.byContradiction hf
      exact h47
    · have h60 : BE L M K := by
        have hf : (¬(BE L M K)) → False := by
          intro h50
          obtain ⟨E, h52⟩ := «postulate:Pasch-inner» H B K M L h1 h49 (by bk)
          have h55 : CO H E L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H E L by bk)))))
          have h56 : CO M E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE M E B by bk)))))
          have h59 : ME M B H L := ⟨E, (show NE M B by bk), (show NE H L by bk), (show CO M B E by bk), (show CO H L E by bk)⟩
          exact h4 h59
        exact Classical.byContradiction hf
      exact h60
    · exact (show BE L M K by bk)
    · have h76 : BE L M K := by
        have hf : (¬(BE L M K)) → False := by
          intro h66
          obtain ⟨E, h69⟩ := «postulate:Pasch-outer» H B K M L h1 (by bk) (by bk)
          have h72 : CO H E L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H E L by bk)))))
          have h73 : CO M B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE M B E by bk)))))
          have h75 : ME M B H L := ⟨E, (show NE M B by bk), (show NE H L by bk), h73, (show CO H L E by bk)⟩
          exact h4 h75
        exact Classical.byContradiction hf
      exact h76
  exact h78

end Euclid
