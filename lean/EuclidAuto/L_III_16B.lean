import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_Euclid4
import EuclidAuto.L_angleorderNC
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearright
import EuclidAuto.L_legsmallerhypotenuse
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_ray4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.16B» (J D P Q A B G F E : 𝕄) (h1 : CI J D P Q) (h2 : ON A J) (h3 : ON B J) (h4 : BE A D B) (h5 : PA D G F A G) (h6 : PA E A A B A) (h7 : AO F A B E A B) :
    IC G J := by
  obtain ⟨X, h8⟩ := id h5
  obtain ⟨Y, h12⟩ := id h6
  have h19 : RR B A E := «lemma:collinearright» Y A E B (by bk) (by bk) (by bk)
  have h20 : RR E A B := «lemma:8.2» B A E h19
  have h22 : RA A D B := «lemma:ray4» A B D (Or.inr (Or.inr (h4))) (by bk)
  have h23 : NC F A B := («lemma:angleorderNC» F A B E A B h7).1
  have h34 : NE G A := by
    intro h25
    have h27 : RR X A D := by have hr := (show RR X G D by bk); subst h25; exact hr
    have h29 : RR F A D := «lemma:collinearright» X A D F h27 (by bk) (by bk)
    have h30 : RR F A B := «lemma:8.3» F A D B h29 h22
    have h31 : EA F A B E A B := «lemma:Euclid4» F A B E A B h30 h20
    have h32 : AO F A B F A B := «lemma:angleorderrespectscongruence» F A B E A B F A B h7 h31
    have h33 : ¬(AO F A B F A B) := «lemma:angletrichotomy» F A B F A B h32
    exact h33 h32
  have h36 : CO A G X := «lemma:collinear4» F A G X (by bk) (by bk) (by bk)
  have h38 : RR A G D := «lemma:collinearright» X G D A (by bk) (by bk) (by bk)
  have h39 : LT G D A D := («lemma:legsmallerhypotenuse» A G D h38).2
  have h40 : EE D A P Q := «axiom:circle-center-radius» J D P Q A h1 h2
  have h42 : LT G D P Q := «lemma:lessthancongruence» G D A D P Q h39 (by bk)
  have h43 : EE G D D G := «cn:equalityreverse» G D
  have h44 : LT D G P Q := «lemma:lessthancongruence2» G D P Q D G h42 h43
  have h46 : IC G J := ⟨D, P, Q, h1, Or.inr (h44)⟩
  exact h46

end Euclid
