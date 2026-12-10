import EuclidAuto.Basic
import EuclidAuto.L_Euclid4
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_angleordertransitive
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_angletrichotomy2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equaltorightisright
import EuclidAuto.L_extension
import EuclidAuto.L_fivehelper
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_supplementinequality
import EuclidAuto.L_supplementofright
import EuclidAuto.Prop11
import EuclidAuto.Prop13
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:halfangleisacute» (A B C D E F P Q R : 𝕄) (h1 : AS A B C D E F P Q R) (h2 : EA A B C D E F) :
    AC A B C := by
  have h4 : NC A B C := «lemma:equalanglesNC» D E F A B C (by bk)
  obtain ⟨U, h7⟩ := «lemma:extension» A B A B (by bk) (by bk)
  have h11 : RT A B C C B U := «proposition:13» U B A C (by bk) (by bk)
  have h12 : AO D E F C B U := «lemma:fivehelper» A B C D E F P Q R C B U h1 h11
  have h13 : AO A B C C B U := «lemma:angleorderrespectscongruence2» D E F C B U A B C h12 h2
  obtain ⟨G, h14⟩ := «proposition:11» A B U (by bk)
  have h15 : NC A B G := «lemma:rightangleNC» A B G h14
  have h19 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h22 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl (show G = G by bk))) (by bk)
  have h23 : SU A B C C U := ⟨h19, (show BE A B U by bk)⟩
  have h24 : SU A B G G U := ⟨h22, (show BE A B U by bk)⟩
  have h25 : (RR U B G) ∧ (RR G B U) := «lemma:supplementofright» A B G G U h24 h14
  have h34 : ¬(EA A B C A B G) := by
    intro h27
    have h28 : RR A B C := «lemma:equaltorightisright» A B G A B C h14 h27
    have h29 : (RR U B C) ∧ (RR C B U) := «lemma:supplementofright» A B C C U h23 h28
    have h31 : EA A B C C B U := «lemma:Euclid4» A B C C B U h28 (by bk)
    have h32 : AO A B C A B C := «lemma:angleorderrespectscongruence» A B C C B U A B C h13 h31
    have h33 : ¬(AO A B C A B C) := «lemma:angletrichotomy» A B C A B C h32
    exact h33 h32
  have h41 : ¬(AO A B G A B C) := by
    intro h35
    have h36 : AO C B U G B U := «lemma:supplementinequality» A B C C U A B G G U h23 h24 h35
    have h37 : AO A B C G B U := «lemma:angleordertransitive» A B C C B U G B U h13 h36
    have h38 : EA A B G G B U := «lemma:Euclid4» A B G G B U h14 (by bk)
    have h39 : AO A B C A B G := «lemma:angleorderrespectscongruence» A B C G B U A B G h37 h38
    have h40 : ¬(AO A B C A B G) := «lemma:angletrichotomy» A B G A B C h35
    exact h40 h39
  have h42 : AO A B C A B G := «lemma:angletrichotomy2» A B C A B G h4 h15 h34 h41
  have h43 : AC A B C := ⟨A, B, G, h14, h42⟩
  exact h43

end Euclid
