import EuclidAuto.Basic
import EuclidAuto.L_3_7b
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_collinear4
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_ray1
import EuclidAuto.L_ray3
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.L_supplements
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:supplementinequality» (A B C D F a b c d f : 𝕄) (h1 : SU A B C D F) (h2 : SU a b c d f) (h3 : AO a b c A B C) :
    AO D B F d b f := by
  obtain ⟨P, R, Q, h4⟩ := id h3
  have h8 : NC A B R := «lemma:equalanglesNC» a b c A B R (by bk)
  have h9 : (RA B C D) ∧ (BE A B F) := h1
  have h14 : (BE B P A) ∨ (A = P) ∨ (BE B A P) := «lemma:ray1» B A P (by bk)
  have h25 : BE F B P := by
    rcases h14 with h16 | h19 | h22
    · have h17 : BE F B P := «axiom:innertransitivity» F B A P (by bk) h16
      exact h17
    · have h20 : BE F B P := by have hr := (show BE F B A by bk); subst h19; exact hr
      exact h20
    · have h23 : BE F B P := «lemma:3.7b» F B A P (by bk) h22
      exact h23
  have h52 : NC F P Q := by
    have hf : (CO F P Q) → False := by
      intro h26
      have h27 : CO B A P := «lemma:rayimpliescollinear» B A P (by bk)
      have h28 : CO A B F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B F by bk)))))
      have h31 : CO B F P := «lemma:collinear4» A B F P h28 (by bk) (by bk)
      have h34 : CO P Q B := «lemma:collinear4» F P Q B h26 (by bk) (by bk)
      have h39 : CO B Q A := «lemma:collinear4» P B Q A (by bk) (by bk) (by bk)
      have h40 : CO P R Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P R Q by bk)))))
      have h44 : CO Q R B := «lemma:collinear4» P Q R B (by bk) (by bk) (by bk)
      have h47 : NE B Q := «lemma:raystrict» B C Q (by bk)
      have h49 : CO B R A := «lemma:collinear4» Q B R A (by bk) (by bk) (by bk)
      exact nc_co_false (show NC A B R by bk) (show CO A B R by bk)
    exact nc_of_not_co hf
  obtain ⟨M, h53⟩ := «postulate:Pasch-inner» F B P Q R h25 (by bk) h52
  have h59 : NE B R := by
    intro h57
    have h58 : CO A B R := Or.inr (Or.inr (Or.inl h57))
    exact nc_co_false h8 h58
  have h60 : RA B R R := «lemma:ray4» B R R (Or.inr (Or.inl (show R = R by bk))) h59
  have h61 : SU A B R R F := ⟨h60, (show BE A B F by bk)⟩
  have h63 : EA R B F d b f := «lemma:supplements» A B R a b c R F d f (by bk) h61 h2
  have h66 : RA B F F := «lemma:ray4» B F F (Or.inr (Or.inl (show F = F by bk))) (by bk)
  have h68 : NC R B F := «lemma:equalanglesNC» d b f R B F (by bk)
  have h82 : NC F B Q := by
    have hf : (CO F B Q) → False := by
      intro h69
      have h71 : CO Q M B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE Q M B by bk)))))
      have h74 : CO B F M := «lemma:collinear4» Q B F M (by bk) (by bk) (by bk)
      have h75 : CO F M R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F M R by bk)))))
      have h80 : CO F B R := «lemma:collinear4» M F B R (by bk) (by bk) (by bk)
      exact nc_co_false h68 (show CO R B F by bk)
    exact nc_of_not_co hf
  have h87 : RA B M Q := «lemma:ray4» B Q M (Or.inr (Or.inr ((show BE B M Q by bk)))) (by bk)
  have h88 : RA B Q M := «lemma:ray5» B M Q h87
  have h89 : EA F B Q F B M := «lemma:equalangleshelper» F B Q F B Q F M (by bk) (by bk) h88
  have h93 : AO F B Q F B R := ⟨F, M, R, (show BE F M R by bk), (show RA B F F by bk), (show RA B R R by bk), h89⟩
  have h94 : EA f b d F B R := «lemma:equalanglesflip» d b f R B F (by bk)
  have h96 : AO F B Q f b d := «lemma:angleorderrespectscongruence» F B Q F B R f b d h93 h94
  have h99 : RA B Q D := «lemma:ray3» B C Q D (by bk) (by bk)
  have h100 : EA F B Q F B D := «lemma:equalangleshelper» F B Q F B Q F D (by bk) (by bk) h99
  have h110 : NC F B D := by
    have hf : (CO F B D) → False := by
      intro h101
      have h102 : CO B Q D := «lemma:rayimpliescollinear» B Q D h99
      have h105 : NE B D := «lemma:raystrict» B Q D h99
      have h107 : CO B Q F := «lemma:collinear4» D B Q F (by bk) (by bk) (by bk)
      exact nc_co_false (show NC F B Q by bk) (show CO F B Q by bk)
    exact nc_of_not_co hf
  have h112 : EA F B Q D B F := «lemma:equalanglestransitive» F B Q F B D D B F h100 (by bk)
  have h114 : AO D B F f b d := «lemma:angleorderrespectscongruence2» F B Q f b d D B F h96 (by bk)
  have h115 : NC f b d := «lemma:equalanglesNC» F B R f b d (by bk)
  have h118 : NC d b f := by
    have hf : (CO d b f) → False := by
      intro h116
      exact nc_co_false h115 (show CO f b d by bk)
    exact nc_of_not_co hf
  have h120 : AO D B F d b f := «lemma:angleorderrespectscongruence» D B F f b d d b f h114 (by bk)
  exact h120

end Euclid
