import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:paralleldef2A» (A B C D : 𝕄) (h1 : TP A B C D) :
    PR A B C D := by
  have h2 : (NE A B) ∧ (NE C D) ∧ (¬(ME A B C D)) ∧ (SS C D A B) := h1
  have h3 : NE A B := h2.1
  have h4 : NE C D := h2.2.1
  have h5 : ¬(ME A B C D) := h2.2.2.1
  have h6 : SS C D A B := h2.2.2.2
  obtain ⟨e, a, b, h7⟩ := id h6
  have h8 : CO A B a := h7.1
  have h9 : CO A B b := h7.2.1
  have h10 : BE C a e := h7.2.2.1
  have h11 : BE D b e := h7.2.2.2.1
  have h12 : CO C a e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
  have h13 : CO D b e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
  have h14 : NE a e := («lemma:betweennotequal» C a e h10).1
  have h15 : NE C e := («lemma:betweennotequal» C a e h10).2.2
  have h16 : NE D e := («lemma:betweennotequal» D b e h11).2.2
  have h17 : NE e D := «lemma:inequalitysymmetric» D e h16
  have h31 : NE a b := by
    intro h18
    have h19 : CO C a e := h12
    have h20 : CO D a e := by subst h18; exact h13
    have h21 : CO a e C := («lemma:collinearorder» C a e h19).2.1
    have h22 : CO a e D := («lemma:collinearorder» D a e h20).2.1
    have h23 : CO e C D := «lemma:collinear4» a e C D h21 h22 h14
    have h24 : CO e D C := («lemma:collinearorder» e C D h23).2.2.2.1
    have h25 : CO e D b := («lemma:collinearorder» D b e h13).2.2.1
    have h26 : CO D C b := «lemma:collinear4» e D C b h24 h25 h17
    have h27 : CO C D b := («lemma:collinearorder» D C b h26).1
    have h28 : CO A B b := h7.2.1
    have h29 : ME A B C D := ⟨b, h3, h4, h28, h27⟩
    have h30 : ¬(ME A B C D) := h2.2.2.1
    exact h30 h29
  have h41 : NC C e D := by
    have hf : (CO C e D) → False := by
      intro h32
      have h33 : CO C e a := («lemma:collinearorder» C a e h12).2.2.2.1
      have h34 : CO e D a := «lemma:collinear4» C e D a h32 h33 h15
      have h35 : CO e D C := («lemma:collinearorder» C e D h32).2.1
      have h36 : CO D C a := «lemma:collinear4» e D C a h35 h34 h17
      have h37 : CO C D a := («lemma:collinearorder» D C a h36).1
      have h38 : CO A B a := h7.1
      have h39 : ME A B C D := ⟨a, h3, h4, h38, h37⟩
      have h40 : ¬(ME A B C D) := h2.2.2.1
      exact h40 h39
    exact nc_of_not_co hf
  have h42 : BE C a e := h7.2.2.1
  have h43 : BE D b e := h7.2.2.2.1
  obtain ⟨M, h44⟩ := «postulate:Pasch-inner» C a e D b h42 h43 h41
  have h45 : BE C M b := h44.1
  have h46 : BE D M a := h44.2
  have h47 : BE a M D := «axiom:betweennesssymmetry» D M a h46
  have h48 : C = C := «cn:equalityreflexive» C
  have h49 : CO C D C := Or.inr (Or.inl h48)
  have h50 : D = D := «cn:equalityreflexive» D
  have h51 : CO C D D := Or.inr (Or.inr (Or.inl h50))
  have h52 : (NE A B) ∧ (NE C D) ∧ (CO A B a) ∧ (CO A B b) ∧ (NE a b) ∧ (CO C D C) ∧ (CO C D D) ∧ (NE C D) ∧ (¬(ME A B C D)) ∧ (BE a M D) ∧ (BE C M b) := ⟨h3, h4, h8, h9, h31, h49, h51, h4, h5, h47, h45⟩
  have h53 : PR A B C D := ⟨a, b, C, D, M, h3, h4, h8, h9, h31, h49, h51, h4, h5, h47, h45⟩
  exact h53

end Euclid
