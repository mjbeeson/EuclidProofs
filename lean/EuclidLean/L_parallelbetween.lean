import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_collinearorder
import EuclidLean.L_parallelNC

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:parallelbetween» (H B K M L : 𝕄) (h1 : BE H B K) (h2 : PR M B H L) (h3 : CO L M K) :
    BE L M K := by
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h4'⟩ := id h2
  have h4 : ¬(ME M B H L) := h4'.2.2.2.2.2.2.2.2.1
  have h5 : NC M B H := («lemma:parallelNC» M B H L h2).1
  have h6 : NC M H L := («lemma:parallelNC» M B H L h2).2.1
  have h7 : NE M B := («lemma:NCdistinct» M B H h5).1
  have h8 : NE H L := («lemma:NCdistinct» M H L h6).2.1
  have h9 : NC M L H := («lemma:NCorder» M H L h6).2.2.2.1
  have h10 : CO M L K := («lemma:collinearorder» L M K h3).1
  have h11 : CO H B K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  have h12 : M = M := «cn:equalityreflexive» M
  have h13 : L = L := «cn:equalityreflexive» L
  have h14 : B = B := «cn:equalityreflexive» B
  have h15 : H = H := «cn:equalityreflexive» H
  have h21 : NE M K := by
    intro h16
    have h17 : CO H B M := by subst h16; exact h11
    have h18 : CO M B H := («lemma:collinearorder» H B M h17).2.2.2.2
    have h19 : CO H L H := Or.inr (Or.inl h15)
    have h20 : ME M B H L := ⟨H, h7, h8, h18, h19⟩
    exact h4 h20
  have h22 : NC M L H := («lemma:NCorder» M H L h6).2.2.2.1
  have h23 : CO M L M := Or.inr (Or.inl h12)
  have h24 : NC M K H := «lemma:NChelper» M L H M K h22 h23 h10 h21
  have h25 : NC H M K := («lemma:NCorder» M K H h24).2.2.1
  have h26 : (L = M) ∨ (L = K) ∨ (M = K) ∨ (BE M L K) ∨ (BE L M K) ∨ (BE L K M) := h3
  have h78 : BE L M K := by
    rcases h26 with h28 | h36 | h44 | h49 | h62 | h65
    · have h34 : BE L M K := by
        have hf : (¬(BE L M K)) → False := by
          intro h29
          have h30 : CO M B M := Or.inr (Or.inl h12)
          have h31 : CO H L L := Or.inr (Or.inr (Or.inl h13))
          have h32 : CO H L M := by subst h28; exact h31
          have h33 : ME M B H L := ⟨M, h7, h8, h30, h32⟩
          exact h4 h33
        exact Classical.byContradiction hf
      exact h34
    · have h42 : BE L M K := by
        have hf : (¬(BE L M K)) → False := by
          intro h37
          have h38 : CO H B L := by subst h36; exact h11
          have h39 : CO H L B := («lemma:collinearorder» H B L h38).2.2.2.1
          have h40 : CO M B B := Or.inr (Or.inr (Or.inl h14))
          have h41 : ME M B H L := ⟨B, h7, h8, h40, h39⟩
          exact h4 h41
        exact Classical.byContradiction hf
      exact h42
    · have h47 : BE L M K := by
        have hf : (¬(BE L M K)) → False := by
          intro h45
          have h46 : NE M K := h21
          exact h46 h44
        exact Classical.byContradiction hf
      exact h47
    · have h60 : BE L M K := by
        have hf : (¬(BE L M K)) → False := by
          intro h50
          have h51 : NC H K M := («lemma:NCorder» H M K h25).2.2.2.1
          obtain ⟨E, h52⟩ := «postulate:Pasch-inner» H B K M L h1 h49 h51
          have h53 : BE H E L := h52.1
          have h54 : BE M E B := h52.2
          have h55 : CO H E L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h53))))
          have h56 : CO M E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h54))))
          have h57 : CO H L E := («lemma:collinearorder» H E L h55).2.2.2.1
          have h58 : CO M B E := («lemma:collinearorder» M E B h56).2.2.2.1
          have h59 : ME M B H L := ⟨E, h7, h8, h58, h57⟩
          exact h4 h59
        exact Classical.byContradiction hf
      exact h60
    · have h63 : BE L M K := h62
      exact h63
    · have h76 : BE L M K := by
        have hf : (¬(BE L M K)) → False := by
          intro h66
          have h67 : NC M L H := h9
          have h68 : BE M K L := «axiom:betweennesssymmetry» L K M h65
          obtain ⟨E, h69⟩ := «postulate:Pasch-outer» H B K M L h1 h68 h67
          have h70 : BE H E L := h69.1
          have h71 : BE M B E := h69.2
          have h72 : CO H E L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h70))))
          have h73 : CO M B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h71))))
          have h74 : CO H L E := («lemma:collinearorder» H E L h72).2.2.2.1
          have h75 : ME M B H L := ⟨E, h7, h8, h73, h74⟩
          exact h4 h75
        exact Classical.byContradiction hf
      exact h76
  exact h78

end Euclid
