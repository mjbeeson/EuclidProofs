import EuclidLean.Basic
import EuclidLean.L_NCorder
import EuclidLean.L_collinearorder
import EuclidLean.L_crisscross
import EuclidLean.L_parallelNC
import EuclidLean.L_samenotopposite
import EuclidLean.Prop33

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:33B» (A B C D : 𝕄) (h1 : PR A B C D) (h2 : EE A B C D) (h3 : SS A C B D) :
    (PR A C B D) ∧ (EE A C B D) := by
  have h15 : ¬(CR A C B D) := by
    intro h4
    obtain ⟨M, h5⟩ := id h4
    have h6 : BE A M C := h5.1
    have h7 : BE B M D := h5.2
    have h8 : CO B M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
    have h9 : CO B D M := («lemma:collinearorder» B M D h8).2.2.2.1
    have h10 : NC A B D := («lemma:parallelNC» A B C D h1).2.2.2
    have h11 : NC B D A := («lemma:NCorder» A B D h10).2.1
    have h12 : (BE A M C) ∧ (CO B D M) ∧ (NC B D A) := ⟨h6, h9, h11⟩
    have h13 : OS A B D C := ⟨M, h6, h9, h11⟩
    have h14 : ¬(OS A B D C) := «lemma:samenotopposite» A C B D h3
    exact h14 h13
  have h16 : CR A D C B := «lemma:crisscross» A B C D h1 h15
  obtain ⟨m, h17⟩ := id h16
  have h18 : BE A m D := h17.1
  have h19 : BE C m B := h17.2
  have h20 : BE B m C := «axiom:betweennesssymmetry» C m B h19
  have h21 : (PR A C B D) ∧ (EE A C B D) := «proposition:33» A B C D m h1 h2 h18 h20
  exact h21

end Euclid
