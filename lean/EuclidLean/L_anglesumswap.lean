import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_anglesumcongruence
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesumswap» (A B C D E F U V W : 𝕄) (h1 : AS A B C D E F U V W) :
    AS D E F A B C U V W := by
  obtain ⟨X, h2⟩ := id h1
  have h3 : EA A B C U V X := h2.1
  have h4 : EA D E F X V W := h2.2.1
  have h5 : BE U X W := h2.2.2
  have h6 : EA U V X A B C := «lemma:equalanglessymmetric» A B C U V X h3
  have h7 : NC A B C := «lemma:equalanglesNC» U V X A B C h6
  have h8 : EA X V W D E F := «lemma:equalanglessymmetric» D E F X V W h4
  have h9 : NC D E F := «lemma:equalanglesNC» X V W D E F h8
  have h10 : EA C B A X V U := «lemma:equalanglesflip» A B C U V X h3
  have h11 : EA A B C C B A := «lemma:ABCequalsCBA» A B C h7
  have h12 : EA A B C X V U := «lemma:equalanglestransitive» A B C C B A X V U h11 h10
  have h13 : EA F E D W V X := «lemma:equalanglesflip» D E F X V W h4
  have h14 : EA D E F F E D := «lemma:ABCequalsCBA» D E F h9
  have h15 : EA D E F W V X := «lemma:equalanglestransitive» D E F F E D W V X h14 h13
  have h16 : BE W X U := «axiom:betweennesssymmetry» U X W h5
  have h17 : AS D E F A B C W V U := ⟨X, h15, h12, h16⟩
  have h18 : NC U V X := «lemma:equalanglesNC» A B C U V X h3
  have h19 : CO U X W := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h20 : NE U W := («lemma:betweennotequal» U X W h5).2.2
  have h21 : NE U V := («lemma:NCdistinct» U V X h18).1
  have h22 : CO U W X := («lemma:collinearorder» U X W h19).2.2.2.1
  have h29 : NC U V W := by
    have hf : (CO U V W) → False := by
      intro h23
      have h24 : CO U W V := («lemma:collinearorder» U V W h23).2.2.2.1
      have h25 : U = U := «cn:equalityreflexive» U
      have h26 : CO U W U := Or.inr (Or.inl h25)
      have h27 : CO V X U := «lemma:collinear5» U W V X U h20 h24 h22 h26
      have h28 : CO U V X := («lemma:collinearorder» V X U h27).2.2.1
      exact nc_co_false h18 h28
    exact nc_of_not_co hf
  have h30 : NC W V U := («lemma:NCorder» U V W h29).2.2.2.2
  have h31 : EA W V U U V W := «lemma:ABCequalsCBA» W V U h30
  have h32 : AS D E F A B C U V W := «lemma:anglesumcongruence» D E F A B C W V U U V W h17 h31
  exact h32

end Euclid
