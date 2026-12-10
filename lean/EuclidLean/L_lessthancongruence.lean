import EuclidLean.Basic
import EuclidLean.L_betweennesspreserved
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_doublereverse
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_localextension

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:lessthancongruence» (A B C D E F : 𝕄) (h1 : LT A B C D) (h2 : EE C D E F) :
    LT A B E F := by
  obtain ⟨G, h3⟩ := id h1
  have h4 : BE C G D := h3.1
  have h5 : EE C G A B := h3.2
  have h6 : NE C D := («lemma:betweennotequal» C G D h4).2.2
  have h7 : NE E F := «axiom:nocollapse» C D E F h6 h2
  have h10 : NE F E := by
    intro h8
    have h9 : E = F := «lemma:equalitysymmetric» F E h8
    exact h7 h9
  obtain ⟨P, h11⟩ := «lemma:localextension» F E F h10 h7
  have h12 : BE F E P := h11.1
  have h13 : BE P E F := «axiom:betweennesssymmetry» F E P h12
  have h14 : NE P E := («lemma:betweennotequal» P E F h13).2.1
  have h15 : NE C G := («lemma:betweennotequal» C G D h4).2.1
  have h16 : NE A B := «axiom:nocollapse» C G A B h15 h5
  obtain ⟨H, h17⟩ := «lemma:extension» P E A B h14 h16
  have h22 : NE D C := by
    intro h18
    have h19 : BE C G D := h3.1
    have h20 : BE C G C := by subst h18; exact h4
    have h21 : ¬(BE C G C) := «axiom:betweennessidentity» C G
    exact h21 h20
  have h23 : NE P E := («lemma:betweennotequal» P E F h13).2.1
  have h24 : NE E P := «lemma:inequalitysymmetric» P E h23
  obtain ⟨Q, h25⟩ := «lemma:extension» D C E P h22 h24
  have h26 : BE D C Q := h25.1
  have h27 : EE C Q E P := h25.2
  have h28 : BE Q C D := «axiom:betweennesssymmetry» D C Q h26
  have h29 : EE Q C C Q := «cn:equalityreverse» Q C
  have h30 : EE Q C E P := «lemma:congruencetransitive» Q C C Q E P h29 h27
  have h31 : EE E P P E := «cn:equalityreverse» E P
  have h32 : EE Q C P E := «lemma:congruencetransitive» Q C E P P E h30 h31
  have h33 : EE Q D P F := «cn:sumofparts» Q C P E D F h32 h2 h28 h13
  have h34 : EE C G A B := h3.2
  have h35 : EE E H A B := h17.2
  have h36 : EE A B E H := «lemma:congruencesymmetric» E H A B h35
  have h37 : EE C G E H := «lemma:congruencetransitive» C G A B E H h34 h36
  have h38 : EE Q D P F := h33
  have h39 : EE C D E F := h2
  have h40 : EE Q C P E := h32
  have h41 : EE C G E H := h37
  have h42 : BE Q C G := «axiom:innertransitivity» Q C D G h28 h4
  have h43 : BE P E H := h17.1
  have h44 : EE D G F H := «axiom:5-line» C G E H Q D P F h41 h38 h39 h42 h43 h40
  have h45 : EE G D H F := («lemma:doublereverse» D G F H h44).2
  have h46 : EE C G E H := h37
  have h47 : EE C D E F := h2
  have h48 : BE E H F := «lemma:betweennesspreserved» C G E H D F h46 h47 h45 h4
  have h49 : LT A B E F := ⟨H, h48, h35⟩
  exact h49

end Euclid
