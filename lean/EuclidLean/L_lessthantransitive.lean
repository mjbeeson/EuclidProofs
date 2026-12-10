import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_6b
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_layoffunique
import EuclidLean.L_ray1
import EuclidLean.L_ray4

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:lessthantransitive» (A B C D E F : 𝕄) (h1 : LT A B C D) (h2 : LT C D E F) :
    LT A B E F := by
  obtain ⟨G, h3⟩ := id h1
  have h4 : BE C G D := h3.1
  have h5 : EE C G A B := h3.2
  obtain ⟨H, h6⟩ := id h2
  have h7 : BE E H F := h6.1
  have h8 : EE E H C D := h6.2
  have h9 : NE E H := («lemma:betweennotequal» E H F h7).2.1
  have h10 : NE C G := («lemma:betweennotequal» C G D h4).2.1
  obtain ⟨K, h11⟩ := «lemma:layoff» E H C G h9 h10
  have h12 : RA E H K := h11.1
  have h13 : EE E K C G := h11.2
  have h14 : EE E K A B := «lemma:congruencetransitive» E K C G A B h13 h5
  have h15 : (BE E K H) ∨ (H = K) ∨ (BE E H K) := «lemma:ray1» E H K h12
  have h53 : BE E K H := by
    rcases h15 with h17 | h19 | h32
    · exact h17
    · have h20 : EE C G E K := «lemma:congruencesymmetric» E K C G h13
      have h21 : EE C G E H := by subst h19; exact h20
      have h22 : EE E H C D := h6.2
      have h23 : EE C G C D := «lemma:congruencetransitive» C G E H C D h21 h22
      have h24 : RA C G D := «lemma:ray4» C D G (Or.inr (Or.inr (h4))) h10
      have h25 : G = G := «cn:equalityreflexive» G
      have h26 : RA C G G := «lemma:ray4» C G G (Or.inr (Or.inl h25)) h10
      have h30 : BE E K H := by
        have hf : (¬(BE E K H)) → False := by
          intro h27
          have h28 : G = D := «lemma:layoffunique» C G G D h26 h24 h23
          have h29 : NE G D := («lemma:betweennotequal» C G D h4).1
          exact h29 h28
        exact Classical.byContradiction hf
      exact h30
    · have h33 : EE C D E H := «lemma:congruencesymmetric» E H C D h8
      have h34 : NE C D := («lemma:betweennotequal» C G D h4).2.2
      have h35 : NE H K := («lemma:betweennotequal» E H K h32).1
      obtain ⟨J, h36⟩ := «lemma:extension» C D H K h34 h35
      have h37 : BE C D J := h36.1
      have h38 : RA C D J := «lemma:ray4» C J D (Or.inr (Or.inr (h37))) h34
      have h39 : RA C D G := «lemma:ray4» C G D (Or.inl h4) h34
      have h40 : EE C D E H := h33
      have h41 : EE D J H K := h36.2
      have h42 : EE C J E K := «cn:sumofparts» C D E H J K h40 h41 h37 h32
      have h43 : EE C J C G := «lemma:congruencetransitive» C J E K C G h42 h13
      have h44 : J = G := «lemma:layoffunique» C D J G h38 h39 h43
      have h45 : BE C D J := h36.1
      have h46 : BE C G D := h3.1
      have h47 : BE G D J := «lemma:3.6a» C G D J h46 h45
      have h51 : BE E K H := by
        have hf : (¬(BE E K H)) → False := by
          intro h48
          have h49 : NE G J := («lemma:betweennotequal» G D J h47).2.2
          have h50 : NE J G := «lemma:inequalitysymmetric» G J h49
          exact h50 h44
        exact Classical.byContradiction hf
      exact h51
  have h54 : BE E H F := h6.1
  have h55 : BE E K F := «lemma:3.6b» E K H F h53 h54
  have h56 : LT A B E F := ⟨K, h55, h14⟩
  exact h56

end Euclid
