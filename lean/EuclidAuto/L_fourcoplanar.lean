import EuclidAuto.Basic
import EuclidAuto.L_insidecrossbar
import EuclidAuto.L_twosides
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:fourcoplanar» (A B C D : 𝕄) (h1 : NE A B) (h2 : NE A C) (h3 : NE A D) (h4 : NE B C) (h5 : NE B D) (h6 : NE C D) :
    (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := by
  have h73 : (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := by
    have hor : (CO A B C) ∨ (NC A B C) := Classical.byCases (fun h : CO A B C => Or.inl h) (fun h => Or.inr (nc_of_not_co h))
    rcases hor with h10 | h15
    · have h11 : CO C D C := Or.inr (Or.inl (show C = C by bk))
      have h12 : ME A B C D := ⟨C, h1, h6, h10, h11⟩
      exact (show (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) by bk)
    · have h71 : (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := by
        have hor : (CO A B D) ∨ (NC A B D) := Classical.byCases (fun h : CO A B D => Or.inl h) (fun h => Or.inr (nc_of_not_co h))
        rcases hor with h17 | h22
        · have h18 : CO C D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
          have h19 : ME A B C D := ⟨D, h1, h6, h17, h18⟩
          exact (show (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) by bk)
        · have h23 : (SS C D A B) ∨ (OS C A B D) := «lemma:twosides» A B C D h1 h6 h15 h22
          have h69 : (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := by
            rcases h23 with h25 | h60
            · have h58 : (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := by
                have hor : (CO A C D) ∨ (NC A C D) := Classical.byCases (fun h : CO A C D => Or.inl h) (fun h => Or.inr (nc_of_not_co h))
                rcases hor with h27 | h32
                · have h28 : CO B D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
                  have h29 : ME A C B D := ⟨D, h2, h5, h27, h28⟩
                  exact (show (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) by bk)
                · have h34 : (SS B D A C) ∨ (OS B A C D) := «lemma:twosides» A C B D h2 h5 (by bk) h32
                  have h56 : (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := by
                    rcases h34 with h36 | h47
                    · obtain ⟨X, h39⟩ := «lemma:insidecrossbar» D C A B (by bk) (by bk)
                      have h42 : CO B X C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B X C by bk)))))
                      have h44 : ME A D B C := ⟨X, h3, h4, (show CO A D X by bk), (show CO B C X by bk)⟩
                      exact (show (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) by bk)
                    · obtain ⟨X, h48⟩ := id h47
                      have h51 : CO B X D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B X D by bk)))))
                      have h53 : ME A C B D := ⟨X, h2, h5, (show CO A C X by bk), (show CO B D X by bk)⟩
                      exact (show (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) by bk)
                  exact h56
              exact h58
            · obtain ⟨X, h61⟩ := id h60
              have h64 : CO C X D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C X D by bk)))))
              have h66 : ME A B C D := ⟨X, h1, h6, (show CO A B X by bk), (show CO C D X by bk)⟩
              exact (show (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) by bk)
          exact h69
      exact h71
  exact h73

end Euclid
