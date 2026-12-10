import EuclidAuto.Basic
import EuclidAuto.L_3_6c
import EuclidAuto.L_acuteplusright
import EuclidAuto.L_angledistinct
import EuclidAuto.L_angleorderNC
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_crossbar2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.Prop23C
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:acuteplusacute» (A B C D E F : 𝕄) (h1 : AC A B C) (h2 : AC D E F) :
    ∃ X Y Z, AS A B C D E F X Y Z := by
  obtain ⟨G, H, J, h3⟩ := id h2
  have h6 : (NC D E F) ∧ (NC G H J) := «lemma:angleorderNC» D E F G H J (by bk)
  obtain ⟨X, Y, R, h8⟩ := «lemma:acuteplusright» A B C G H J h1 (by bk)
  obtain ⟨K, h9⟩ := id h8
  have h13 : (NE A B) ∧ (NE B C) ∧ (NE A C) ∧ (NE X Y) ∧ (NE Y K) ∧ (NE X K) := «lemma:angledistinct» A B C X Y K (by bk)
  have h16 : NC K Y R := «lemma:equalanglesNC» G H J K Y R (by bk)
  obtain ⟨W, V, h19⟩ := «proposition:23C» Y K D E F R (by bk) (by bk) (by bk)
  have h23 : (NE W Y) ∧ (NE Y V) ∧ (NE W V) ∧ (NE D E) ∧ (NE E F) ∧ (NE D F) := «lemma:angledistinct» W Y V D E F (by bk)
  have h28 : RA Y W W := «lemma:ray4» Y W W (Or.inr (Or.inl (show W = W by bk))) (by bk)
  have h29 : RA Y V K := «lemma:ray5» Y K V (by bk)
  have h31 : EA D E F W Y K := «lemma:equalangleshelper» D E F W Y V W K (by bk) h28 h29
  have h32 : NC W Y K := «lemma:equalanglesNC» D E F W Y K h31
  have h34 : EA D E F K Y W := «lemma:equalanglestransitive» D E F W Y K K Y W h31 (by bk)
  have h36 : AO D E F K Y R := «lemma:angleorderrespectscongruence» D E F G H J K Y R (by bk) (by bk)
  have h37 : AO K Y W K Y R := «lemma:angleorderrespectscongruence2» D E F K Y R K Y W h36 (by bk)
  have h40 : RA Y K K := «lemma:ray4» Y K K (Or.inr (Or.inl (show K = K by bk))) (by bk)
  have h43 : RA Y R R := «lemma:ray4» Y R R (Or.inr (Or.inl (show R = R by bk))) (by bk)
  obtain ⟨Z, h44⟩ := «lemma:crossbar2» K Y W R K R h37 (by bk) h40 h43
  have h48 : BE X K Z := «lemma:3.6c» X K R Z (by bk) (by bk)
  have h49 : EA D E F K Y Z := «lemma:equalangleshelper» D E F K Y W K Z h34 h40 (by bk)
  have h50 : AS A B C D E F X Y Z := ⟨K, (show EA A B C X Y K by bk), h49, h48⟩
  exact ⟨X, Y, Z, h50⟩

end Euclid
