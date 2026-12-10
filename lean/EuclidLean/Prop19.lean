import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCorder
import EuclidLean.L_angledistinct
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_angletrichotomy
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_trichotomy1
import EuclidLean.Prop05
import EuclidLean.Prop18

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:19» (A B C : 𝕄) (h1 : TR A B C) (h2 : AO B C A A B C) :
    LT A B A C := by
  have h3 : NC A B C := h1
  have h4 : NC B C A := («lemma:NCorder» A B C h3).2.1
  have h5 : NC A C B := («lemma:NCorder» A B C h3).2.2.2.1
  have h16 : ¬(EE A C A B) := by
    intro h6
    have h7 : EE A B A C := «lemma:congruencesymmetric» A C A B h6
    have h8 : IS A B C := ⟨h1, h7⟩
    have h9 : EA A B C A C B := «proposition:05» A B C h8
    have h10 : EA A C B A B C := «lemma:equalanglessymmetric» A B C A C B h9
    have h11 : NC B C A := h4
    have h12 : EA B C A A C B := «lemma:ABCequalsCBA» B C A h11
    have h13 : EA B C A A B C := «lemma:equalanglestransitive» B C A A C B A B C h12 h10
    have h14 : AO B C A B C A := «lemma:angleorderrespectscongruence» B C A A B C B C A h2 h13
    have h15 : ¬(AO B C A B C A) := «lemma:angletrichotomy» B C A B C A h14
    exact h15 h14
  have h26 : ¬(LT A C A B) := by
    intro h17
    have h18 : TR A C B := h5
    have h19 : AO C B A A C B := «proposition:18» A C B h18 h17
    have h20 : EA A B C C B A := «lemma:ABCequalsCBA» A B C h3
    have h21 : AO A B C A C B := «lemma:angleorderrespectscongruence2» C B A A C B A B C h19 h20
    have h22 : EA B C A A C B := «lemma:ABCequalsCBA» B C A h4
    have h23 : AO A B C B C A := «lemma:angleorderrespectscongruence» A B C A C B B C A h21 h22
    have h24 : AO B C A A B C := h2
    have h25 : ¬(AO A B C B C A) := «lemma:angletrichotomy» B C A A B C h24
    exact h25 h23
  have h27 : EA A B C A B C := «lemma:equalanglesreflexive» A B C h3
  have h28 : NE A B := («lemma:angledistinct» A B C A B C h27).1
  have h29 : NE A C := («lemma:angledistinct» A B C A B C h27).2.2.1
  have h33 : LT A B A C := by
    have hf : (¬(LT A B A C)) → False := by
      intro h30
      have h31 : EE A B A C := «lemma:trichotomy1» A B A C h30 h26 h28 h29
      have h32 : EE A C A B := «lemma:congruencesymmetric» A B A C h31
      exact h16 h32
    exact Classical.byContradiction hf
  exact h33

end Euclid
