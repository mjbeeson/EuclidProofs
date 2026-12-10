import EuclidLean.Basic
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_doublereverse
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_localextension

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:differenceofparts» (A B a b C c : 𝕄) (h1 : EE A B a b) (h2 : EE A C a c) (h3 : BE A B C) (h4 : BE a b c) :
    EE B C b c := by
  have h60 : EE B C b c := by
    have hor : (B = A) ∨ (NE B A) := Classical.byCases (fun h : B = A => Or.inl h) (fun h => Or.inr h)
    rcases hor with h6 | h21
    · have h7 : EE A A a b := by subst h6; exact h1
      have h8 : EE a b A A := «lemma:congruencesymmetric» A A a b h7
      have h12 : a = b := by
        have hf : (NE a b) → False := by
          intro h9
          have h10 : NE A A := «axiom:nocollapse» a b A A h9 h8
          have h11 : A = A := «cn:equalityreflexive» A
          exact h10 h11
        exact Classical.byContradiction hf
      have h13 : EE A C A C := «cn:congruencereflexive» A C
      have h14 : EE B C A C := by subst h6; exact h13
      have h15 : EE B C a c := «lemma:congruencetransitive» B C A C a c h14 h2
      have h16 : EE b c b c := «cn:congruencereflexive» b c
      have h17 : EE b c a c := by subst h12; exact h16
      have h18 : EE a c b c := «lemma:congruencesymmetric» b c a c h17
      have h19 : EE B C b c := «lemma:congruencetransitive» B C a c b c h15 h18
      exact h19
    · have h25 : NE C A := by
        intro h22
        have h23 : BE A B A := by subst h22; exact h3
        have h24 : ¬(BE A B A) := «axiom:betweennessidentity» A B
        exact h24 h23
      have h26 : NE A C := «lemma:inequalitysymmetric» C A h25
      obtain ⟨E, h27⟩ := «lemma:localextension» C A C h25 h26
      have h28 : EE A C a c := h2
      have h29 : BE C A E := h27.1
      have h30 : NE A C := «lemma:inequalitysymmetric» C A h25
      have h31 : NE a c := «axiom:nocollapse» A C a c h30 h28
      have h32 : NE c a := «lemma:inequalitysymmetric» a c h31
      obtain ⟨e, h33⟩ := «lemma:localextension» c a c h32 h31
      have h34 : BE c a e := h33.1
      have h35 : EE A E A C := h27.2
      have h36 : EE a e a c := h33.2
      have h37 : EE E A A E := «cn:equalityreverse» E A
      have h38 : EE E A A C := «lemma:congruencetransitive» E A A E A C h37 h35
      have h39 : EE A C a c := h2
      have h40 : EE E A a c := «lemma:congruencetransitive» E A A C a c h38 h39
      have h41 : EE e a a e := «cn:equalityreverse» e a
      have h42 : EE e a a c := «lemma:congruencetransitive» e a a e a c h41 h36
      have h43 : EE a c e a := «lemma:congruencesymmetric» e a a c h42
      have h44 : EE E A a c := «lemma:congruencetransitive» E A A C a c h38 h39
      have h45 : EE E A e a := «lemma:congruencetransitive» E A a c e a h44 h43
      have h46 : BE E A C := «axiom:betweennesssymmetry» C A E h29
      have h47 : BE e a c := «axiom:betweennesssymmetry» c a e h34
      have h48 : EE E C e c := «cn:sumofparts» E A e a C c h45 h39 h46 h47
      have h49 : EE E C e c := h48
      have h50 : EE E A e a := h45
      have h51 : EE A B a b := h1
      have h52 : BE E A C := h46
      have h53 : BE A B C := h3
      have h54 : BE E A B := «axiom:innertransitivity» E A C B h52 h53
      have h55 : BE e a b := «axiom:innertransitivity» e a c b h47 h4
      have h56 : EE C B c b := «axiom:5-line» A B a b E C e c h51 h49 h39 h54 h55 h50
      have h57 : EE b c B C := («lemma:doublereverse» C B c b h56).1
      have h58 : EE B C b c := «lemma:congruencesymmetric» b c B C h57
      exact h58
  exact h60

end Euclid
