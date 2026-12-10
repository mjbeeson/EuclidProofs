import EuclidAuto.Basic
import EuclidAuto.L_collinearorder
import EuclidAuto.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:parallelflip» (A B C D : 𝕄) (h1 : PR A B C D) :
    (PR B A C D) ∧ (PR A B D C) ∧ (PR B A D C) := by
  obtain ⟨a, b, c, d, M, h2⟩ := id h1
  have h3 : NE A B := h2.1
  have h4 : NE C D := h2.2.1
  have h5 : CO A B a := h2.2.2.1
  have h6 : CO A B b := h2.2.2.2.1
  have h7 : NE a b := h2.2.2.2.2.1
  have h8 : CO C D c := h2.2.2.2.2.2.1
  have h9 : CO C D d := h2.2.2.2.2.2.2.1
  have h10 : NE c d := h2.2.2.2.2.2.2.2.1
  have h11 : ¬(ME A B C D) := h2.2.2.2.2.2.2.2.2.1
  have h12 : BE a M d := h2.2.2.2.2.2.2.2.2.2.1
  have h13 : BE c M b := h2.2.2.2.2.2.2.2.2.2.2
  have h14 : CO B A a := («lemma:collinearorder» A B a h5).1
  have h15 : CO B A b := («lemma:collinearorder» A B b h6).1
  have h16 : CO D C c := («lemma:collinearorder» C D c h8).1
  have h17 : CO D C d := («lemma:collinearorder» C D d h9).1
  have h18 : NE B A := «lemma:inequalitysymmetric» A B h3
  have h19 : NE D C := «lemma:inequalitysymmetric» C D h4
  have h20 : BE d M a := «axiom:betweennesssymmetry» a M d h12
  have h21 : BE b M c := «axiom:betweennesssymmetry» c M b h13
  have h22 : NE d c := «lemma:inequalitysymmetric» c d h10
  have h23 : NE b a := «lemma:inequalitysymmetric» a b h7
  have h31 : ¬(ME A B D C) := by
    intro h24
    obtain ⟨P, h25⟩ := id h24
    have h26 : CO A B P := h25.2.2.1
    have h27 : CO D C P := h25.2.2.2
    have h28 : CO C D P := («lemma:collinearorder» D C P h27).1
    have h29 : (NE A B) ∧ (NE D C) ∧ (CO A B P) ∧ (CO C D P) := ⟨h3, h19, h26, h28⟩
    have h30 : ME A B C D := ⟨P, h3, h4, h26, h28⟩
    exact h11 h30
  have h39 : ¬(ME B A C D) := by
    intro h32
    obtain ⟨P, h33⟩ := id h32
    have h34 : CO B A P := h33.2.2.1
    have h35 : CO C D P := h33.2.2.2
    have h36 : CO A B P := («lemma:collinearorder» B A P h34).1
    have h37 : (NE A B) ∧ (NE C D) ∧ (CO B A P) ∧ (CO C D P) := ⟨h3, h4, h34, h35⟩
    have h38 : ME A B C D := ⟨P, h3, h4, h36, h35⟩
    exact h11 h38
  have h48 : ¬(ME B A D C) := by
    intro h40
    obtain ⟨P, h41⟩ := id h40
    have h42 : CO B A P := h41.2.2.1
    have h43 : CO D C P := h41.2.2.2
    have h44 : CO A B P := («lemma:collinearorder» B A P h42).1
    have h45 : CO C D P := («lemma:collinearorder» D C P h43).1
    have h46 : (NE A B) ∧ (NE C D) ∧ (CO A B P) ∧ (CO C D P) := ⟨h3, h4, h44, h45⟩
    have h47 : ME A B C D := ⟨P, h3, h4, h44, h45⟩
    exact h11 h47
  have h49 : (NE B A) ∧ (NE C D) ∧ (CO B A a) ∧ (CO B A b) ∧ (NE b a) ∧ (CO C D c) ∧ (CO C D d) ∧ (NE c d) ∧ (¬(ME B A C D)) ∧ (BE a M d) ∧ (BE c M b) := ⟨h18, h4, h14, h15, h23, h8, h9, h10, h39, h12, h13⟩
  have h50 : PR B A C D := ⟨b, a, d, c, M, h18, h4, h15, h14, h23, h9, h8, h22, h39, h21, h20⟩
  have h51 : (NE A B) ∧ (NE D C) ∧ (CO A B a) ∧ (CO A B b) ∧ (NE a b) ∧ (CO D C c) ∧ (CO D C d) ∧ (NE d c) ∧ (¬(ME A B D C)) ∧ (BE a M d) ∧ (BE c M b) := ⟨h3, h19, h5, h6, h7, h16, h17, h22, h31, h12, h13⟩
  have h52 : PR A B D C := ⟨b, a, d, c, M, h3, h19, h6, h5, h23, h17, h16, h22, h31, h21, h20⟩
  have h53 : (NE B A) ∧ (NE D C) ∧ (CO B A a) ∧ (CO B A b) ∧ (NE b a) ∧ (CO D C c) ∧ (CO D C d) ∧ (NE d c) ∧ (¬(ME B A D C)) ∧ (BE a M d) ∧ (BE c M b) := ⟨h18, h19, h14, h15, h23, h16, h17, h22, h48, h12, h13⟩
  have h54 : PR B A D C := ⟨b, a, d, c, M, h18, h19, h15, h14, h23, h17, h16, h22, h48, h21, h20⟩
  have h55 : (PR B A C D) ∧ (PR A B D C) ∧ (PR B A D C) := ⟨h50, h52, h54⟩
  exact h55

end Euclid
