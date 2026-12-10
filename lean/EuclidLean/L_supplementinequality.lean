import EuclidLean.Basic
import EuclidLean.L_3_7b
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray1
import EuclidLean.L_ray3
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.L_supplements

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:supplementinequality» (A B C D F a b c d f : 𝕄) (h1 : SU A B C D F) (h2 : SU a b c d f) (h3 : AO a b c A B C) :
    AO D B F d b f := by
  obtain ⟨P, R, Q, h4⟩ := id h3
  have h5 : BE P R Q := h4.1
  have h6 : RA B C Q := h4.2.2.1
  have h7 : EA a b c A B R := h4.2.2.2
  have h8 : NC A B R := «lemma:equalanglesNC» a b c A B R h7
  have h9 : (RA B C D) ∧ (BE A B F) := h1
  have h10 : BE Q R P := «axiom:betweennesssymmetry» P R Q h5
  have h11 : BE A B F := h9.2
  have h12 : BE F B A := «axiom:betweennesssymmetry» A B F h11
  have h13 : RA B A P := h4.2.1
  have h14 : (BE B P A) ∨ (A = P) ∨ (BE B A P) := «lemma:ray1» B A P h13
  have h25 : BE F B P := by
    rcases h14 with h16 | h19 | h22
    · have h17 : BE F B P := «axiom:innertransitivity» F B A P h12 h16
      exact h17
    · have h20 : BE F B P := by subst h19; exact h12
      exact h20
    · have h23 : BE F B P := «lemma:3.7b» F B A P h12 h22
      exact h23
  have h52 : NC F P Q := by
    have hf : (CO F P Q) → False := by
      intro h26
      have h27 : CO B A P := «lemma:rayimpliescollinear» B A P h13
      have h28 : CO A B F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
      have h29 : NE A B := («lemma:betweennotequal» A B F h11).2.1
      have h30 : CO A B P := («lemma:collinearorder» B A P h27).1
      have h31 : CO B F P := «lemma:collinear4» A B F P h28 h30 h29
      have h32 : CO F P B := («lemma:collinearorder» B F P h31).2.1
      have h33 : NE F P := («lemma:betweennotequal» F B P h25).2.2
      have h34 : CO P Q B := «lemma:collinear4» F P Q B h26 h32 h33
      have h35 : CO P B Q := («lemma:collinearorder» P Q B h34).2.2.2.1
      have h36 : CO P B A := («lemma:collinearorder» B A P h27).2.2.1
      have h37 : NE B P := («lemma:betweennotequal» F B P h25).1
      have h38 : NE P B := «lemma:inequalitysymmetric» B P h37
      have h39 : CO B Q A := «lemma:collinear4» P B Q A h35 h36 h38
      have h40 : CO P R Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      have h41 : CO P Q R := («lemma:collinearorder» P R Q h40).2.2.2.1
      have h42 : CO P Q B := («lemma:collinearorder» P B Q h35).2.2.2.1
      have h43 : NE P Q := («lemma:betweennotequal» P R Q h5).2.2
      have h44 : CO Q R B := «lemma:collinear4» P Q R B h41 h42 h43
      have h45 : CO Q B R := («lemma:collinearorder» Q R B h44).2.2.2.1
      have h46 : CO Q B A := («lemma:collinearorder» B Q A h39).1
      have h47 : NE B Q := «lemma:raystrict» B C Q h6
      have h48 : NE Q B := «lemma:inequalitysymmetric» B Q h47
      have h49 : CO B R A := «lemma:collinear4» Q B R A h45 h46 h48
      have h50 : CO A B R := («lemma:collinearorder» B R A h49).2.2.1
      have h51 : NC A B R := h8
      exact nc_co_false h51 h50
    exact nc_of_not_co hf
  obtain ⟨M, h53⟩ := «postulate:Pasch-inner» F B P Q R h25 h10 h52
  have h54 : BE F M R := h53.1
  have h55 : BE Q M B := h53.2
  have h56 : R = R := «cn:equalityreflexive» R
  have h59 : NE B R := by
    intro h57
    have h58 : CO A B R := Or.inr (Or.inr (Or.inl h57))
    exact nc_co_false h8 h58
  have h60 : RA B R R := «lemma:ray4» B R R (Or.inr (Or.inl h56)) h59
  have h61 : SU A B R R F := ⟨h60, h11⟩
  have h62 : EA A B R a b c := «lemma:equalanglessymmetric» a b c A B R h7
  have h63 : EA R B F d b f := «lemma:supplements» A B R a b c R F d f h62 h61 h2
  have h64 : NE B F := («lemma:betweennotequal» A B F h11).1
  have h65 : F = F := «cn:equalityreflexive» F
  have h66 : RA B F F := «lemma:ray4» B F F (Or.inr (Or.inl h65)) h64
  have h67 : EA d b f R B F := «lemma:equalanglessymmetric» R B F d b f h63
  have h68 : NC R B F := «lemma:equalanglesNC» d b f R B F h67
  have h82 : NC F B Q := by
    have hf : (CO F B Q) → False := by
      intro h69
      have h70 : CO Q B F := («lemma:collinearorder» F B Q h69).2.2.2.2
      have h71 : CO Q M B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h55))))
      have h72 : CO Q B M := («lemma:collinearorder» Q M B h71).2.2.2.1
      have h73 : NE Q B := («lemma:betweennotequal» Q M B h55).2.2
      have h74 : CO B F M := «lemma:collinear4» Q B F M h70 h72 h73
      have h75 : CO F M R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h54))))
      have h76 : CO M F B := («lemma:collinearorder» B F M h74).2.2.2.2
      have h77 : CO M F R := («lemma:collinearorder» F M R h75).1
      have h78 : NE F M := («lemma:betweennotequal» F M R h54).2.1
      have h79 : NE M F := «lemma:inequalitysymmetric» F M h78
      have h80 : CO F B R := «lemma:collinear4» M F B R h76 h77 h79
      have h81 : CO R B F := («lemma:collinearorder» F B R h80).2.2.2.2
      exact nc_co_false h68 h81
    exact nc_of_not_co hf
  have h83 : RA B F F := h66
  have h84 : EA F B Q F B Q := «lemma:equalanglesreflexive» F B Q h82
  have h85 : BE B M Q := «axiom:betweennesssymmetry» Q M B h55
  have h86 : NE B M := («lemma:betweennotequal» B M Q h85).2.1
  have h87 : RA B M Q := «lemma:ray4» B Q M (Or.inr (Or.inr (h85))) h86
  have h88 : RA B Q M := «lemma:ray5» B M Q h87
  have h89 : EA F B Q F B M := «lemma:equalangleshelper» F B Q F B Q F M h84 h83 h88
  have h90 : BE R M F := «axiom:betweennesssymmetry» F M R h54
  have h91 : RA B R R := h60
  have h92 : RA B F F := h66
  have h93 : AO F B Q F B R := ⟨F, M, R, h54, h92, h91, h89⟩
  have h94 : EA f b d F B R := «lemma:equalanglesflip» d b f R B F h67
  have h95 : EA F B R f b d := «lemma:equalanglessymmetric» f b d F B R h94
  have h96 : AO F B Q f b d := «lemma:angleorderrespectscongruence» F B Q F B R f b d h93 h94
  have h97 : RA B C Q := h4.2.2.1
  have h98 : RA B C D := h9.1
  have h99 : RA B Q D := «lemma:ray3» B C Q D h97 h98
  have h100 : EA F B Q F B D := «lemma:equalangleshelper» F B Q F B Q F D h84 h92 h99
  have h110 : NC F B D := by
    have hf : (CO F B D) → False := by
      intro h101
      have h102 : CO B Q D := «lemma:rayimpliescollinear» B Q D h99
      have h103 : CO D B Q := («lemma:collinearorder» B Q D h102).2.2.1
      have h104 : CO D B F := («lemma:collinearorder» F B D h101).2.2.2.2
      have h105 : NE B D := «lemma:raystrict» B Q D h99
      have h106 : NE D B := «lemma:inequalitysymmetric» B D h105
      have h107 : CO B Q F := «lemma:collinear4» D B Q F h103 h104 h106
      have h108 : CO F B Q := («lemma:collinearorder» B Q F h107).2.2.1
      have h109 : NC F B Q := h82
      exact nc_co_false h109 h108
    exact nc_of_not_co hf
  have h111 : EA F B D D B F := «lemma:ABCequalsCBA» F B D h110
  have h112 : EA F B Q D B F := «lemma:equalanglestransitive» F B Q F B D D B F h100 h111
  have h113 : EA D B F F B Q := «lemma:equalanglessymmetric» F B Q D B F h112
  have h114 : AO D B F f b d := «lemma:angleorderrespectscongruence2» F B Q f b d D B F h96 h113
  have h115 : NC f b d := «lemma:equalanglesNC» F B R f b d h95
  have h118 : NC d b f := by
    have hf : (CO d b f) → False := by
      intro h116
      have h117 : CO f b d := («lemma:collinearorder» d b f h116).2.2.2.2
      exact nc_co_false h115 h117
    exact nc_of_not_co hf
  have h119 : EA d b f f b d := «lemma:ABCequalsCBA» d b f h118
  have h120 : AO D B F d b f := «lemma:angleorderrespectscongruence» D B F f b d d b f h114 h119
  exact h120

end Euclid
