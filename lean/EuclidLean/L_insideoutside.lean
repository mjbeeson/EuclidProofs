import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_3_7a
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_insidenoton
import EuclidLean.L_nothreeoncircle
import EuclidLean.L_outsidesecant

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:insideoutside» (J E P Q A B C : 𝕄) (h1 : CI J E P Q) (h2 : NE P Q) (h3 : IC A J) (h4 : ON B J) (h5 : BE A B C) :
    OC C J := by
  have h11 : NE A B := by
    intro h8
    have h9 : ON A J := by subst h8; exact h4
    have h10 : ¬(ON A J) := «lemma:insidenoton» J E P Q A h1 h3 h2
    exact h10 h9
  have h12 : NE B A := «lemma:inequalitysymmetric» A B h11
  obtain ⟨X, Y, h20⟩ := «postulate:line-circle» J E P Q A B h1 h3 h12
  have h21 : CO B A X := h20.1
  have h22 : BE B A Y := h20.2.1
  have h23 : ON X J := h20.2.2.1
  have h24 : ON Y J := h20.2.2.2.1
  have h25 : BE X A Y := h20.2.2.2.2
  have h33 : CO A B X := («lemma:collinearorder» B A X h21).1
  have h34 : CO A B Y := Or.inr (Or.inr (Or.inr (Or.inl h22)))
  have h37 : CO B X Y := «lemma:collinear4» A B X Y h33 h34 h11
  have h38 : CO X Y B := («lemma:collinearorder» B X Y h37).2.1
  have h40 : NE B Y := («lemma:betweennotequal» B A Y h22).2.2
  have h41 : NE Y B := «lemma:inequalitysymmetric» B Y h40
  have h42 : NE X Y := («lemma:betweennotequal» X A Y h25).2.2
  have h43 : NE Y X := «lemma:inequalitysymmetric» X Y h42
  have h45 : B = X := «lemma:nothreeoncircle» J E P Q Y B X h1 h2 h24 h4 h23 h38 h41 h43
  have h48 : BE Y A B := «axiom:betweennesssymmetry» B A Y h22
  have h49 : BE Y B C := «lemma:3.7a» Y A B C h48 h5
  have h50 : BE Y A C := «lemma:3.6b» Y A B C h48 h49
  have h54 : NE B C := («lemma:betweennotequal» Y B C h49).1
  have h55 : NE C B := «lemma:inequalitysymmetric» B C h54
  have h57 : NE Y C := («lemma:betweennotequal» Y A C h50).2.2
  have h58 : NE C Y := «lemma:inequalitysymmetric» Y C h57
  have h62 : CO A B C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h63 : CO B Y C := «lemma:collinear4» A B Y C h34 h62 h11
  have h70 : ¬(BE B C Y) := by
    intro h67
    have h68 : BE Y C Y := «lemma:3.7a» Y B C Y h49 h67
    have h69 : ¬(BE Y C Y) := «axiom:betweennessidentity» Y C
    exact h69 h68
  have h76 : LT P Q E C := «lemma:outsidesecant» J E P Q B Y C h1 h2 h4 h24 h40 h63 h55 h58 h70
  obtain ⟨Z, h83⟩ := id h76
  have h84 : BE E Z C := h83.1
  have h85 : EE E Z P Q := h83.2
  have h86 : OC C J := ⟨Z, E, P, Q, h1, h84, h85⟩
  exact h86

end Euclid
