import EuclidLean.Basic
import EuclidLean.L_3_5b
import EuclidLean.L_3_6a
import EuclidLean.L_3_6b
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_differenceofparts
import EuclidLean.L_extension
import EuclidLean.L_extensionunique

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:outerconnectivity» (A B C D : 𝕄) (h1 : BE A B C) (h2 : BE A B D) (h3 : ¬(BE B C D)) (h4 : ¬(BE B D C)) :
    C = D := by
  have h8 : NE A C := by
    intro h5
    have h6 : BE A B A := by subst h5; exact h1
    have h7 : ¬(BE A B A) := «axiom:betweennessidentity» A B
    exact h7 h6
  have h9 : NE A D := («lemma:betweennotequal» A B D h2).2.2
  obtain ⟨E, h10⟩ := «lemma:extension» A C A D h8 h9
  have h11 : BE A C E := h10.1
  have h12 : BE A B E := «lemma:3.6b» A B C E h1 h11
  have h16 : NE A D := by
    intro h13
    have h14 : BE A B A := by subst h13; exact h2
    have h15 : ¬(BE A B A) := «axiom:betweennessidentity» A B
    exact h15 h14
  have h17 : NE A C := («lemma:betweennotequal» A C E h11).2.1
  obtain ⟨F, h18⟩ := «lemma:extension» A D A C h16 h17
  have h19 : BE A D F := h18.1
  have h20 : BE A B D := h2
  have h21 : BE F D A := «axiom:betweennesssymmetry» A D F h19
  have h22 : BE D B A := «axiom:betweennesssymmetry» A B D h20
  have h23 : BE F B A := «lemma:3.5b» F D A B h21 h22
  have h24 : BE A B F := «axiom:betweennesssymmetry» F B A h23
  have h25 : EE D F A C := h18.2
  have h26 : EE F D D F := «cn:equalityreverse» F D
  have h27 : EE F D A C := «lemma:congruencetransitive» F D D F A C h26 h25
  have h28 : EE C E A D := h10.2
  have h29 : EE A D C E := «lemma:congruencesymmetric» C E A D h28
  have h30 : EE D A A D := «cn:equalityreverse» D A
  have h31 : EE D A C E := «lemma:congruencetransitive» D A A D C E h30 h29
  have h32 : EE F A A E := «cn:sumofparts» F D A C A E h27 h31 h21 h11
  have h33 : EE A E F A := «lemma:congruencesymmetric» F A A E h32
  have h34 : EE F A A F := «cn:equalityreverse» F A
  have h35 : EE A E A F := «lemma:congruencetransitive» A E F A A F h33 h34
  have h36 : EE A B A B := «cn:congruencereflexive» A B
  have h37 : EE B E B F := «lemma:differenceofparts» A B A B E F h36 h35 h12 h24
  have h38 : BE A B F := h24
  have h39 : BE A B E := h12
  have h40 : EE B E B F := h37
  have h41 : E = F := «lemma:extensionunique» A B E F h39 h38 h40
  have h42 : BE A C E := h10.1
  have h43 : BE A D E := by subst h41; exact h19
  have h44 : BE A B C := h1
  have h45 : BE A B D := h2
  have h46 : BE B C E := «lemma:3.6a» A B C E h44 h42
  have h47 : BE B D E := «lemma:3.6a» A B D E h45 h43
  have h48 : C = D := «axiom:connectivity» B C E D h46 h47 h3 h4
  exact h48

end Euclid
