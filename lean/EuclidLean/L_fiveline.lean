import EuclidLean.Basic
import EuclidLean.L_betweennesspreserved
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_interior5

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:fiveline» (A B C a b c D d : 𝕄) (h1 : CO A B C) (h2 : EE A B a b) (h3 : EE B C b c) (h4 : EE A D a d) (h5 : EE C D c d) (h6 : EE A C a c) (h7 : NE A C) :
    EE B D b d := by
  have h8 : (A = B) ∨ (A = C) ∨ (B = C) ∨ (BE B A C) ∨ (BE A B C) ∨ (BE A C B) := h1
  have h9 : (A = B) ∨ (B = C) ∨ (BE B A C) ∨ (BE A B C) ∨ (BE A C B) := Or.elim h8 (fun h => Or.inl h) (fun h => Or.elim h (fun h => False.elim (h7 h)) (fun h => Or.elim h (fun h => Or.inr (Or.inl h)) (fun h => Or.elim h (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.elim h (fun h => Or.inr (Or.inr (Or.inr (Or.inl h)))) (fun h => (fun h => Or.inr (Or.inr (Or.inr (Or.inr (h))))) h)))))
  have h49 : EE B D b d := by
    rcases h9 with h11 | h21 | h31 | h39 | h43
    · have h12 : EE B B a b := by subst h11; exact h2
      have h13 : EE a b B B := «lemma:congruencesymmetric» B B a b h12
      have h17 : a = b := by
        have hf : (NE a b) → False := by
          intro h14
          have h15 : NE B B := «axiom:nocollapse» a b B B h14 h13
          have h16 : B = B := «cn:equalityreflexive» B
          exact h15 h16
        exact Classical.byContradiction hf
      have h18 : EE B D a d := by subst h11; exact h4
      have h19 : EE B D b d := by subst h17; exact h18
      exact h19
    · have h22 : EE B B b c := by subst h21; exact h3
      have h23 : EE b c B B := «lemma:congruencesymmetric» B B b c h22
      have h27 : b = c := by
        have hf : (NE b c) → False := by
          intro h24
          have h25 : NE B B := «axiom:nocollapse» b c B B h24 h23
          have h26 : B = B := «cn:equalityreflexive» B
          exact h25 h26
        exact Classical.byContradiction hf
      have h28 : EE B D c d := by subst h21; exact h5
      have h29 : EE B D b d := by subst h27; exact h28
      exact h29
    · have h32 : BE C A B := «axiom:betweennesssymmetry» B A C h31
      have h33 : EE C A c a := («lemma:congruenceflip» A C a c h6).1
      have h34 : EE C B c b := («lemma:congruenceflip» B C b c h3).1
      have h35 : BE c a b := «lemma:betweennesspreserved» C A c a B b h33 h34 h2 h32
      have h36 : EE D B d b := «axiom:5-line» A B a b C D c d h2 h5 h4 h32 h35 h33
      have h37 : EE B D b d := («lemma:congruenceflip» D B d b h36).1
      exact h37
    · have h40 : BE a b c := «lemma:betweennesspreserved» A B a b C c h2 h6 h3 h39
      have h41 : EE B D b d := «lemma:interior5» A B C a b c D d h39 h40 h2 h3 h4 h5
      exact h41
    · have h44 : EE C B c b := («lemma:congruenceflip» B C b c h3).1
      have h45 : BE a c b := «lemma:betweennesspreserved» A C a c B b h6 h2 h44 h43
      have h46 : EE D B d b := «axiom:5-line» C B c b A D a d h44 h4 h5 h43 h45 h6
      have h47 : EE B D b d := («lemma:congruenceflip» D B d b h46).1
      exact h47
  exact h49

end Euclid
