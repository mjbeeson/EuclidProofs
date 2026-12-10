import EuclidLean.Basic
import EuclidLean.L_3_7a
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_differenceofparts
import EuclidLean.L_extension
import EuclidLean.L_lessthanadditive
import EuclidLean.L_lessthanbetween
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:21helper» (B A E C : 𝕄) (h1 : TG B A A E B E) (h2 : BE A E C) :
    TT B A A C B E E C := by
  obtain ⟨H, h3⟩ := id h1
  have h4 : BE B A H := h3.1
  have h5 : NE B A := («lemma:betweennotequal» B A H h4).2.1
  have h6 : EE A H A E := h3.2.1
  have h7 : LT B E B H := h3.2.2
  have h20 : NE B E := by
    intro h8
    have h9 : LT B B B H := by subst h8; exact h7
    obtain ⟨K, h10⟩ := id h9
    have h11 : BE B K H := h10.1
    have h12 : EE B K B B := h10.2
    have h16 : B = K := by
      have hf : (NE B K) → False := by
        intro h13
        have h14 : NE B B := «axiom:nocollapse» B K B B h13 h12
        have h15 : B = B := «cn:equalityreflexive» B
        exact h14 h15
      exact Classical.byContradiction hf
    have h17 : BE B B H := by subst h16; exact h11
    have h18 : NE B B := («lemma:betweennotequal» B B H h17).2.1
    have h19 : B = B := «cn:equalityreflexive» B
    exact h18 h19
  have h21 : NE A C := («lemma:betweennotequal» A E C h2).2.2
  obtain ⟨F, h22⟩ := «lemma:extension» B A A C h5 h21
  have h23 : BE B A F := h22.1
  have h24 : EE A F A C := h22.2
  have h25 : NE E C := («lemma:betweennotequal» A E C h2).1
  obtain ⟨G, h26⟩ := «lemma:extension» B E E C h20 h25
  have h27 : EE E G E C := h26.2
  have h28 : EE A C A F := «lemma:congruencesymmetric» A F A C h24
  have h29 : EE A E A H := «lemma:congruencesymmetric» A H A E h6
  have h30 : EE A E A E := «cn:congruencereflexive» A E
  have h31 : LT A E A C := ⟨E, h2, h30⟩
  have h32 : LT A E A F := «lemma:lessthancongruence» A E A C A F h31 h28
  have h33 : LT A H A F := «lemma:lessthancongruence2» A E A F A H h32 h29
  have h34 : RA A H F := ⟨B, h23, h4⟩
  have h35 : BE A H F := «lemma:lessthanbetween» A H F h33 h34
  have h36 : EE E C H F := «lemma:differenceofparts» A E A H C F h29 h28 h2 h35
  have h37 : EE E G H F := «lemma:congruencetransitive» E G E C H F h27 h36
  have h38 : LT B E B H := h3.2.2
  have h39 : BE B E G := h26.1
  have h40 : BE B A H := h3.1
  have h41 : BE A H F := h35
  have h42 : BE B H F := «lemma:3.7a» B A H F h40 h41
  have h43 : LT B G B F := «lemma:lessthanadditive» B E B H G F h38 h39 h42 h37
  have h44 : TG B A A C B G := ⟨F, h23, h24, h43⟩
  have h45 : TT B A A C B E E C := ⟨G, h39, h27, h44⟩
  exact h45

end Euclid
