import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCorder
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_extensionunique
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_ray4
import EuclidLean.Prop20
import EuclidLean.Prop24

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.08A» (J M A D E F : 𝕄) (h1 : CI J M M A) (h2 : BE D M A) (h3 : OC D J) (h4 : EE M A M E) (h5 : EE M A M F) (h6 : CR F M E D) (h7 : NC D M E) (h8 : NC D M F) :
    (LT E D A D) ∧ (LT F D E D) := by
  obtain ⟨Q, h9⟩ := id h6
  have h10 : BE F Q M := h9.1
  have h11 : BE E Q D := h9.2
  have h12 : EE M E M A := «lemma:congruencesymmetric» M A M E h4
  have h13 : EE M F M A := «lemma:congruencesymmetric» M A M F h5
  have h14 : EE M E M F := «lemma:congruencetransitive» M E M A M F h12 h5
  have h15 : BE A M D := «axiom:betweennesssymmetry» D M A h2
  have h16 : NE M D := («lemma:betweennotequal» A M D h15).1
  have h17 : NE D M := «lemma:inequalitysymmetric» M D h16
  have h18 : D = D := «cn:equalityreflexive» D
  have h19 : RA M D D := «lemma:ray4» M D D (Or.inr (Or.inl h18)) h16
  have h20 : NE F M := («lemma:betweennotequal» F Q M h10).2.2
  have h21 : NE M F := «lemma:inequalitysymmetric» F M h20
  have h22 : BE M Q F := «axiom:betweennesssymmetry» F Q M h10
  have h23 : RA M F Q := «lemma:ray4» M Q F (Or.inl h22) h21
  have h24 : NE A M := («lemma:betweennotequal» A M D h15).2.1
  have h25 : NE M A := «lemma:inequalitysymmetric» A M h24
  have h26 : NE M E := «axiom:nocollapse» M A M E h25 h4
  have h27 : E = E := «cn:equalityreflexive» E
  have h28 : RA M E E := «lemma:ray4» M E E (Or.inr (Or.inl h27)) h26
  have h29 : EA D M F D M F := «lemma:equalanglesreflexive» D M F h8
  have h30 : EA D M F D M Q := «lemma:equalangleshelper» D M F D M F D Q h29 h19 h23
  have h31 : BE D Q E := «axiom:betweennesssymmetry» E Q D h11
  have h32 : AO D M F D M E := ⟨D, Q, E, h31, h19, h28, h30⟩
  have h33 : EA D M F F M D := «lemma:ABCequalsCBA» D M F h8
  have h34 : EA F M D D M F := «lemma:equalanglessymmetric» D M F F M D h33
  have h35 : AO F M D D M E := «lemma:angleorderrespectscongruence2» D M F D M E F M D h32 h34
  have h36 : EA D M E E M D := «lemma:ABCequalsCBA» D M E h7
  have h37 : EA E M D D M E := «lemma:equalanglessymmetric» D M E E M D h36
  have h38 : AO F M D E M D := «lemma:angleorderrespectscongruence» F M D D M E E M D h35 h37
  have h39 : NC M D E := («lemma:NCorder» D M E h7).1
  have h40 : TR M D E := h39
  have h41 : TG D M M E D E := «proposition:20» M D E h40
  obtain ⟨X, h42⟩ := id h41
  have h43 : BE D M X := h42.1
  have h44 : EE M X M E := h42.2.1
  have h45 : LT D E D X := h42.2.2
  have h46 : EE M E M X := «lemma:congruencesymmetric» M X M E h44
  have h47 : EE M A M X := «lemma:congruencetransitive» M A M E M X h4 h46
  have h48 : A = X := «lemma:extensionunique» D M A X h2 h43 h47
  have h49 : LT D E D A := by subst h48; exact h45
  have h50 : EE D E E D := «cn:equalityreverse» D E
  have h51 : LT E D D A := «lemma:lessthancongruence2» D E D A E D h49 h50
  have h52 : EE D A A D := «cn:equalityreverse» D A
  have h53 : LT E D A D := «lemma:lessthancongruence» E D D A A D h51 h52
  have h54 : NC M E D := («lemma:NCorder» D M E h7).2.1
  have h55 : TR M E D := h54
  have h56 : NC M F D := («lemma:NCorder» D M F h8).2.1
  have h57 : TR M F D := h56
  have h58 : EE M D M D := «cn:congruencereflexive» M D
  have h59 : LT F D E D := «proposition:24» M E D M F D h55 h57 h14 h58 h38
  have h60 : (LT E D A D) ∧ (LT F D E D) := ⟨h53, h59⟩
  exact h60

end Euclid
