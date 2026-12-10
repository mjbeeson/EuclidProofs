import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinearbetween» (A E B C F D H : 𝕄) (h1 : CO A E B) (h2 : CO C F D) (h3 : NE A B) (h4 : NE C D) (h5 : NE A E) (h6 : NE F D) (h7 : ¬(ME A B C D)) (h8 : BE A H D) (h9 : CO E F H) :
    BE E H F := by
  have h22 : NE H E := by
    intro h10
    have h12 : CO A H B := by subst h10; exact h1
    have h14 : CO A H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
    have h18 : CO A B D := «lemma:collinear4» H A B D (by bk) (by bk) (by bk)
    have h20 : CO C D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
    have h21 : ME A B C D := ⟨D, h3, h4, h18, h20⟩
    exact h7 h21
  have h33 : NE H F := by
    intro h23
    have h24 : CO A H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
    have h25 : CO A F D := by subst h23; exact h24
    have h28 : CO D A C := «lemma:collinear4» F D A C (by bk) (by bk) h6
    have h31 : CO A B A := Or.inr (Or.inl (show A = A by bk))
    have h32 : ME A B C D := ⟨A, h3, h4, h31, (show CO C D A by bk)⟩
    exact h7 h32
  have h61 : ¬(BE E F H) := by
    intro h34
    have h45 : NC D A E := by
      have hf : (CO D A E) → False := by
        intro h36
        have h40 : CO A B D := «lemma:collinear4» E A B D (by bk) (by bk) (by bk)
        have h42 : CO C D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
        have h44 : ME A B C D := ⟨D, h3, h4, h40, h42⟩
        exact h7 h44
      exact nc_of_not_co hf
    obtain ⟨Q, h46⟩ := «postulate:Pasch-outer» E F H D A h34 (by bk) h45
    have h49 : CO E Q A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E Q A by bk)))))
    have h50 : CO D F Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D F Q by bk)))))
    have h54 : CO A Q B := «lemma:collinear4» E A Q B (by bk) (by bk) (by bk)
    have h58 : CO D Q C := «lemma:collinear4» F D Q C (by bk) (by bk) h6
    have h60 : ME A B C D := ⟨Q, h3, h4, (show CO A B Q by bk), (show CO C D Q by bk)⟩
    exact h7 h60
  have h90 : ¬(BE F E H) := by
    intro h62
    have h73 : NC A D F := by
      have hf : (CO A D F) → False := by
        intro h64
        have h67 : CO D C A := «lemma:collinear4» F D C A (by bk) (by bk) h6
        have h70 : CO A B A := Or.inr (Or.inl (show A = A by bk))
        have h72 : ME A B C D := ⟨A, h3, h4, h70, (show CO C D A by bk)⟩
        exact h7 h72
      exact nc_of_not_co hf
    obtain ⟨R, h74⟩ := «postulate:Pasch-outer» F E H A D h62 (by bk) h73
    have h77 : CO F R D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F R D by bk)))))
    have h78 : CO A E R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E R by bk)))))
    have h81 : CO D R C := «lemma:collinear4» F D R C (by bk) (by bk) h6
    have h87 : CO A R B := «lemma:collinear4» E A R B (by bk) (by bk) (by bk)
    have h89 : ME A B C D := ⟨R, h3, h4, (show CO A B R by bk), (show CO C D R by bk)⟩
    exact h7 h89
  have h96 : NE E F := by
    intro h91
    have h94 : CO A B F := by have hr := (show CO A B E by bk); subst h91; exact hr
    have h95 : ME A B C D := ⟨F, h3, h4, h94, (show CO C D F by bk)⟩
    exact h7 h95
  have h98 : (E = F) ∨ (E = H) ∨ (F = H) ∨ (BE F E H) ∨ (BE E F H) ∨ (BE E H F) := (show CO E F H by bk)
  have h127 : BE E H F := by
    rcases h98 with h100 | h105 | h110 | h115 | h120 | h125
    · have h103 : BE E H F := by
        have hf : (¬(BE E H F)) → False := by
          intro h101
          exact (show NE E F by bk) h100
        exact Classical.byContradiction hf
      exact h103
    · have h108 : BE E H F := by
        have hf : (¬(BE E H F)) → False := by
          intro h106
          exact (show NE E H by bk) h105
        exact Classical.byContradiction hf
      exact h108
    · have h113 : BE E H F := by
        have hf : (¬(BE E H F)) → False := by
          intro h111
          exact (show NE F H by bk) h110
        exact Classical.byContradiction hf
      exact h113
    · have h118 : BE E H F := by
        have hf : (¬(BE E H F)) → False := by
          intro h116
          exact (show ¬(BE F E H) by bk) h115
        exact Classical.byContradiction hf
      exact h118
    · have h123 : BE E H F := by
        have hf : (¬(BE E H F)) → False := by
          intro h121
          exact (show ¬(BE E F H) by bk) h120
        exact Classical.byContradiction hf
      exact h123
    · exact h125
  exact h127

end Euclid
