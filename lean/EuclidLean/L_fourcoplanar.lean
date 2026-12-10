import EuclidLean.Basic
import EuclidLean.L_NCorder
import EuclidLean.L_collinearorder
import EuclidLean.L_insidecrossbar
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_twosides

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:fourcoplanar» (A B C D : 𝕄) (h1 : NE A B) (h2 : NE A C) (h3 : NE A D) (h4 : NE B C) (h5 : NE B D) (h6 : NE C D) :
    (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := by
  have h7 : C = C := «cn:equalityreflexive» C
  have h8 : D = D := «cn:equalityreflexive» D
  have h73 : (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := by
    have hor : (CO A B C) ∨ (NC A B C) := Classical.byCases (fun h : CO A B C => Or.inl h) (fun h => Or.inr (nc_of_not_co h))
    rcases hor with h10 | h15
    · have h11 : CO C D C := Or.inr (Or.inl h7)
      have h12 : ME A B C D := ⟨C, h1, h6, h10, h11⟩
      have h13 : (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := Or.inl h12
      exact h13
    · have h71 : (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := by
        have hor : (CO A B D) ∨ (NC A B D) := Classical.byCases (fun h : CO A B D => Or.inl h) (fun h => Or.inr (nc_of_not_co h))
        rcases hor with h17 | h22
        · have h18 : CO C D D := Or.inr (Or.inr (Or.inl h8))
          have h19 : ME A B C D := ⟨D, h1, h6, h17, h18⟩
          have h20 : (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := Or.inl h19
          exact h20
        · have h23 : (SS C D A B) ∨ (OS C A B D) := «lemma:twosides» A B C D h1 h6 h15 h22
          have h69 : (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := by
            rcases h23 with h25 | h60
            · have h58 : (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := by
                have hor : (CO A C D) ∨ (NC A C D) := Classical.byCases (fun h : CO A C D => Or.inl h) (fun h => Or.inr (nc_of_not_co h))
                rcases hor with h27 | h32
                · have h28 : CO B D D := Or.inr (Or.inr (Or.inl h8))
                  have h29 : ME A C B D := ⟨D, h2, h5, h27, h28⟩
                  have h30 : (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := Or.inr (Or.inl h29)
                  exact h30
                · have h33 : NC A C B := («lemma:NCorder» A B C h15).2.2.2.1
                  have h34 : (SS B D A C) ∨ (OS B A C D) := «lemma:twosides» A C B D h2 h5 h33 h32
                  have h56 : (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := by
                    rcases h34 with h36 | h47
                    · have h37 : SS D C A B := («lemma:samesidesymmetric» C D A B h25).1
                      have h38 : SS D B A C := («lemma:samesidesymmetric» B D A C h36).1
                      obtain ⟨X, h39⟩ := «lemma:insidecrossbar» D C A B h37 h38
                      have h40 : CO A D X := h39.1
                      have h41 : BE B X C := h39.2
                      have h42 : CO B X C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h41))))
                      have h43 : CO B C X := («lemma:collinearorder» B X C h42).2.2.2.1
                      have h44 : ME A D B C := ⟨X, h3, h4, h40, h43⟩
                      have h45 : (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := Or.inr (Or.inr (h44))
                      exact h45
                    · obtain ⟨X, h48⟩ := id h47
                      have h49 : BE B X D := h48.1
                      have h50 : CO A C X := h48.2.1
                      have h51 : CO B X D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h49))))
                      have h52 : CO B D X := («lemma:collinearorder» B X D h51).2.2.2.1
                      have h53 : ME A C B D := ⟨X, h2, h5, h50, h52⟩
                      have h54 : (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := Or.inr (Or.inl h53)
                      exact h54
                  exact h56
              exact h58
            · obtain ⟨X, h61⟩ := id h60
              have h62 : BE C X D := h61.1
              have h63 : CO A B X := h61.2.1
              have h64 : CO C X D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h62))))
              have h65 : CO C D X := («lemma:collinearorder» C X D h64).2.2.2.1
              have h66 : ME A B C D := ⟨X, h1, h6, h63, h65⟩
              have h67 : (ME A B C D) ∨ (ME A C B D) ∨ (ME A D B C) := Or.inl h66
              exact h67
          exact h69
      exact h71
  exact h73

end Euclid
