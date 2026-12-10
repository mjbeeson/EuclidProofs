import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_betweennotequal
import EuclidAuto.L_congruenceflip
import EuclidAuto.L_congruencesymmetric
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_doublereverse
import EuclidAuto.L_equalitysymmetric
import EuclidAuto.L_extension

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:interior5» (A B C a b c D d : 𝕄) (h1 : BE A B C) (h2 : BE a b c) (h3 : EE A B a b) (h4 : EE B C b c) (h5 : EE A D a d) (h6 : EE C D c d) :
    EE B D b d := by
  have h7 : NE B C := («lemma:betweennotequal» A B C h1).1
  have h8 : NE A C := («lemma:betweennotequal» A B C h1).2.2
  have h11 : NE C A := by
    intro h9
    have h10 : A = C := «lemma:equalitysymmetric» C A h9
    exact h8 h10
  obtain ⟨M, h12⟩ := «lemma:extension» C A B C h11 h7
  have h13 : EE A M B C := h12.2
  have h14 : EE A M M A := «cn:equalityreverse» A M
  have h15 : EE M A A M := «lemma:congruencesymmetric» A M M A h14
  have h16 : EE M A B C := «lemma:congruencetransitive» M A A M B C h15 h13
  have h17 : EE B C b c := h4
  have h18 : NE B C := h7
  have h19 : NE b c := «axiom:nocollapse» B C b c h18 h17
  have h20 : NE a c := («lemma:betweennotequal» a b c h2).2.2
  have h23 : NE c a := by
    intro h21
    have h22 : a = c := «lemma:equalitysymmetric» c a h21
    exact h20 h22
  obtain ⟨m, h24⟩ := «lemma:extension» c a b c h23 h19
  have h25 : BE c a m := h24.1
  have h26 : EE a m b c := h24.2
  have h27 : EE m a a m := «cn:equalityreverse» m a
  have h28 : EE m a b c := «lemma:congruencetransitive» m a a m b c h27 h26
  have h29 : EE M A B C := h16
  have h30 : EE B C b c := h4
  have h31 : EE b c m a := «lemma:congruencesymmetric» m a b c h28
  have h32 : EE B C m a := «lemma:congruencetransitive» B C b c m a h30 h31
  have h33 : EE M A m a := «lemma:congruencetransitive» M A B C m a h29 h32
  have h34 : EE A B a b := h3
  have h35 : EE B C b c := h4
  have h36 : EE A C a c := «cn:sumofparts» A B a b C c h34 h35 h1 h2
  have h37 : EE c a C A := («lemma:doublereverse» A C a c h36).1
  have h38 : EE C A c a := «lemma:congruencesymmetric» c a C A h37
  have h39 : BE C A M := h12.1
  have h40 : BE C B A := «axiom:betweennesssymmetry» A B C h1
  have h41 : BE B A M := «lemma:3.6a» C B A M h40 h39
  have h42 : BE c b a := «axiom:betweennesssymmetry» a b c h2
  have h43 : BE b a m := «lemma:3.6a» c b a m h42 h25
  have h44 : EE A M a m := («lemma:congruenceflip» M A m a h33).1
  have h45 : EE A D a d := h5
  have h46 : EE D M d m := «axiom:5-line» A M a m C D c d h44 h6 h45 h39 h25 h38
  have h47 : EE M A m a := h33
  have h48 : BE m a b := «axiom:betweennesssymmetry» b a m h43
  have h49 : BE M A B := «axiom:betweennesssymmetry» B A M h41
  have h50 : EE A D a d := h5
  have h51 : EE M D m d := («lemma:congruenceflip» D M d m h46).1
  have h52 : EE A B a b := h3
  have h53 : EE D B d b := «axiom:5-line» A B a b M D m d h52 h51 h50 h49 h48 h47
  have h54 : EE B D b d := («lemma:congruenceflip» D B d b h53).1
  exact h54

end Euclid
