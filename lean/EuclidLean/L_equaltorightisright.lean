import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_doublereverse
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray5
import EuclidLean.L_raystrict

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:equaltorightisright» (A B C a b c : 𝕄) (h1 : RR A B C) (h2 : EA a b c A B C) :
    RR a b c := by
  have h3 : EA A B C a b c := «lemma:equalanglessymmetric» a b c A B C h2
  obtain ⟨E, F, e, f, h4⟩ := id h3
  have h5 : RA B A E := h4.1
  have h6 : RA B C F := h4.2.1
  have h7 : RA b a e := h4.2.2.1
  have h8 : RA b c f := h4.2.2.2.1
  have h9 : EE B E b e := h4.2.2.2.2.1
  have h10 : EE B F b f := h4.2.2.2.2.2.1
  have h11 : EE E F e f := h4.2.2.2.2.2.2.1
  have h12 : RR A B F := «lemma:8.3» A B C F h1 h6
  have h13 : RR F B A := «lemma:8.2» A B F h12
  have h14 : RR F B E := «lemma:8.3» F B A E h13 h5
  have h15 : RR E B F := «lemma:8.2» F B E h14
  have h16 : NE B E := «lemma:raystrict» B A E h5
  have h17 : NE E B := «lemma:inequalitysymmetric» B E h16
  obtain ⟨W, h18⟩ := id h15
  have h19 : BE E B W := h18.1
  have h20 : EE E B W B := h18.2.1
  have h21 : EE E F W F := h18.2.2.1
  have h22 : NE B F := h18.2.2.2
  have h23 : NE b e := «axiom:nocollapse» B E b e h16 h9
  have h24 : NE e b := «lemma:inequalitysymmetric» b e h23
  obtain ⟨w, h25⟩ := «lemma:extension» e b e b h24 h24
  have h26 : BE e b w := h25.1
  have h27 : EE b w e b := h25.2
  have h28 : EE e b E B := («lemma:doublereverse» B E b e h9).1
  have h29 : EE b w E B := «lemma:congruencetransitive» b w e b E B h27 h28
  have h30 : EE E B B W := («lemma:congruenceflip» E B W B h20).2.2
  have h31 : EE b w B W := «lemma:congruencetransitive» b w E B B W h29 h30
  have h32 : EE b f B F := «lemma:congruencesymmetric» B F b f h10
  have h33 : EE e f E F := «lemma:congruencesymmetric» E F e f h11
  have h34 : EE e w E W := «cn:sumofparts» e b E B w W h28 h31 h26 h19
  have h35 : EE f w F W := «axiom:5-line» b w B W e f E F h31 h33 h32 h26 h19 h28
  have h36 : EE e b B W := «lemma:congruencetransitive» e b E B B W h28 h30
  have h37 : EE B W b w := «lemma:congruencesymmetric» b w B W h31
  have h38 : EE e b b w := «lemma:congruencetransitive» e b B W b w h36 h37
  have h39 : EE e b w b := («lemma:congruenceflip» e b b w h38).2.2
  have h40 : EE e f W F := «lemma:congruencetransitive» e f E F W F h33 h21
  have h41 : EE W F w f := («lemma:doublereverse» f w F W h35).1
  have h42 : EE e f w f := «lemma:congruencetransitive» e f W F w f h40 h41
  have h43 : NE b f := «lemma:raystrict» b c f h8
  have h44 : (BE e b w) ∧ (EE e b w b) ∧ (EE e f w f) ∧ (NE b f) := ⟨h26, h39, h42, h43⟩
  have h45 : RR e b f := ⟨w, h26, h39, h42, h43⟩
  have h46 : RA b f c := «lemma:ray5» b c f h8
  have h47 : RR e b c := «lemma:8.3» e b f c h45 h46
  have h48 : RR c b e := «lemma:8.2» e b c h47
  have h49 : RA b e a := «lemma:ray5» b a e h7
  have h50 : RR c b a := «lemma:8.3» c b e a h48 h49
  have h51 : RR a b c := «lemma:8.2» c b a h50
  exact h51

end Euclid
