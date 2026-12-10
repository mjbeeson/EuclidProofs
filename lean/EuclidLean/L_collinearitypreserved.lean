import EuclidLean.Basic
import EuclidLean.L_betweennesspreserved
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinearitypreserved» (A B C a b c : 𝕄) (h1 : CO A B C) (h2 : EE A B a b) (h3 : EE A C a c) (h4 : EE B C b c) :
    CO a b c := by
  have h5 : EE C B B C := «cn:equalityreverse» C B
  have h6 : EE C B b c := «lemma:congruencetransitive» C B B C b c h5 h4
  have h7 : EE b c c b := «cn:equalityreverse» b c
  have h8 : EE C B c b := «lemma:congruencetransitive» C B b c c b h6 h7
  have h9 : EE a b b a := «cn:equalityreverse» a b
  have h10 : EE A B b a := «lemma:congruencetransitive» A B a b b a h2 h9
  have h11 : EE A B B A := «cn:equalityreverse» A B
  have h12 : EE B A A B := «lemma:congruencesymmetric» A B B A h11
  have h13 : EE B A b a := «lemma:congruencetransitive» B A A B b a h12 h10
  have h14 : (A = B) ∨ (A = C) ∨ (B = C) ∨ (BE B A C) ∨ (BE A B C) ∨ (BE A C B) := h1
  have h58 : CO a b c := by
    rcases h14 with h16 | h26 | h36 | h46 | h50 | h54
    · have h17 : EE A B a b := h2
      have h18 : EE A A a b := by subst h16; exact h2
      have h19 : EE a b A A := «lemma:congruencesymmetric» A A a b h18
      have h23 : a = b := by
        have hf : (NE a b) → False := by
          intro h20
          have h21 : NE A A := «axiom:nocollapse» a b A A h20 h19
          have h22 : A = A := «cn:equalityreflexive» A
          exact h21 h22
        exact Classical.byContradiction hf
      have h24 : CO a b c := Or.inl h23
      exact h24
    · have h27 : EE A C a c := h3
      have h28 : EE A A a c := by subst h26; exact h3
      have h29 : EE a c A A := «lemma:congruencesymmetric» A A a c h28
      have h33 : a = c := by
        have hf : (NE a c) → False := by
          intro h30
          have h31 : NE A A := «axiom:nocollapse» a c A A h30 h29
          have h32 : A = A := «cn:equalityreflexive» A
          exact h31 h32
        exact Classical.byContradiction hf
      have h34 : CO a b c := Or.inr (Or.inl h33)
      exact h34
    · have h37 : EE B C b c := h4
      have h38 : EE B B b c := by subst h36; exact h4
      have h39 : EE b c B B := «lemma:congruencesymmetric» B B b c h38
      have h43 : b = c := by
        have hf : (NE b c) → False := by
          intro h40
          have h41 : NE B B := «axiom:nocollapse» b c B B h40 h39
          have h42 : B = B := «cn:equalityreflexive» B
          exact h41 h42
        exact Classical.byContradiction hf
      have h44 : CO a b c := Or.inr (Or.inr (Or.inl h43))
      exact h44
    · have h47 : BE b a c := «lemma:betweennesspreserved» B A b a C c h13 h4 h3 h46
      have h48 : CO a b c := Or.inr (Or.inr (Or.inr (Or.inl h47)))
      exact h48
    · have h51 : BE a b c := «lemma:betweennesspreserved» A B a b C c h2 h3 h4 h50
      have h52 : CO a b c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h51))))
      exact h52
    · have h55 : BE a c b := «lemma:betweennesspreserved» A C a c B b h3 h2 h8 h54
      have h56 : CO a b c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h55)))))
      exact h56
  exact h58

end Euclid
