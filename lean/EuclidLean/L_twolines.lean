import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear1
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:twolines» (A B C D E F : 𝕄) (h1 : CU A B C D E) (h2 : CU A B C D F) (h3 : NC B C D) :
    E = F := by
  have h4 : (BE A E B) ∧ (BE C E D) ∧ (NC A B C) ∧ (NC A B D) := h1
  have h5 : BE A E B := h4.1
  have h6 : (BE A F B) ∧ (BE C F D) ∧ (NC A B C) ∧ (NC A B D) := h2
  have h7 : BE A F B := h6.1
  have h8 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h9 : CO A B E := («lemma:collinearorder» A E B h8).2.2.2.1
  have h10 : CO A F B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
  have h11 : CO A B F := («lemma:collinearorder» A F B h10).2.2.2.1
  have h12 : CO A B E := h9
  have h13 : NE A B := («lemma:betweennotequal» A F B h7).2.2
  have h14 : CO B E F := «lemma:collinear4» A B E F h12 h11 h13
  have h15 : CO E F B := («lemma:collinearorder» B E F h14).2.1
  have h16 : BE C E D := h4.2.1
  have h17 : CO C E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16))))
  have h18 : BE C F D := h6.2.1
  have h19 : CO C F D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h18))))
  have h20 : CO C D F := («lemma:collinearorder» C F D h19).2.2.2.1
  have h21 : CO C E D := h17
  have h22 : CO C D E := («lemma:collinearorder» C E D h21).2.2.2.1
  have h23 : CO C D F := h20
  have h24 : NE C D := («lemma:betweennotequal» C F D h18).2.2
  have h25 : CO D E F := «lemma:collinear4» C D E F h22 h23 h24
  have h26 : CO E F D := («lemma:collinearorder» D E F h25).2.1
  have h27 : CO C D E := h22
  have h28 : CO D C E := «lemma:collinear1» C D E h27
  have h29 : CO D C F := «lemma:collinear1» C D F h23
  have h30 : BE D E C := «axiom:betweennesssymmetry» C E D h16
  have h31 : NE D C := («lemma:betweennotequal» D E C h30).2.2
  have h32 : CO C E F := «lemma:collinear4» D C E F h28 h29 h31
  have h33 : CO E F C := («lemma:collinearorder» C E F h32).2.1
  have h34 : CO E F B := h15
  have h35 : CO E F C := h33
  have h36 : CO E F D := h26
  have h46 : E = F := by
    have hf : (NE E F) → False := by
      intro h37
      have h38 : CO F B C := «lemma:collinear4» E F B C h34 h35 h37
      have h39 : CO F B D := «lemma:collinear4» E F B D h34 h36 h37
      have h44 : NE F B := by
        intro h40
        have h41 : CO F C D := Or.inr (Or.inr (Or.inr (Or.inl h18)))
        have h42 : CO B C D := by subst h40; exact h41
        have h43 : NC B C D := h3
        exact nc_co_false h43 h42
      have h45 : CO B C D := «lemma:collinear4» F B C D h38 h39 h44
      exact nc_co_false h3 h45
    exact Classical.byContradiction hf
  exact h46

end Euclid
