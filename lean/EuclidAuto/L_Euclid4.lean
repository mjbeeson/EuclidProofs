import EuclidAuto.Basic
import EuclidAuto.L_10_12
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_TGflip
import EuclidAuto.L_TGsymmetric
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_doublereverse
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_layoff
import EuclidAuto.L_layoffunique
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.Prop20
import EuclidAuto.Prop22
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:Euclid4» (A B C a b c : 𝕄) (h1 : RR A B C) (h2 : RR a b c) :
    EA A B C a b c := by
  obtain ⟨D, h3⟩ := id h1
  obtain ⟨d, h7⟩ := id h2
  obtain ⟨p, h14⟩ := «lemma:layoff» b a B A (by bk) (by bk)
  obtain ⟨q, h16⟩ := «lemma:layoff» b c B C (by bk) (by bk)
  have h18 : RR a b q := «lemma:8.3» a b c q h2 (by bk)
  have h19 : RR q b a := «lemma:8.2» a b q h18
  have h20 : RR q b p := «lemma:8.3» q b a p h19 (by bk)
  have h21 : RR p b q := «lemma:8.2» q b p h20
  obtain ⟨r, h22⟩ := id h21
  have h24 : NC p b q := «lemma:rightangleNC» p b q h21
  have h27 : NC b q p := by
    have hf : (CO b q p) → False := by
      intro h25
      exact nc_co_false h24 (show CO p b q by bk)
    exact nc_of_not_co hf
  have h30 : NC q p b := by
    have hf : (CO q p b) → False := by
      intro h28
      exact nc_co_false h24 (show CO p b q by bk)
    exact nc_of_not_co hf
  have h31 : TR p b q := h24
  have h32 : TR b q p := h27
  have h33 : TR q p b := h30
  have h34 : TG b p p q b q := «proposition:20» p b q h31
  have h35 : TG q b b p q p := «proposition:20» b q p h32
  have h36 : TG p q q b p b := «proposition:20» q p b h33
  have h37 : TG b q b p q p := («lemma:TGflip» q b b p q p h35).1
  have h38 : TG b q b p p q := («lemma:TGflip» b q b p q p h37).2
  have h39 : TG q b p q p b := «lemma:TGsymmetric» p q q b p b h36
  have h40 : TG b q p q p b := («lemma:TGflip» q b p q p b h39).1
  have h41 : TG b q p q b p := («lemma:TGflip» b q p q p b h40).2
  obtain ⟨E, F, h42⟩ := «proposition:22» b q b p p q B A h38 h41 h34 (by bk)
  have h48 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h51 : EE B E B A := «lemma:congruencetransitive» B E b p B A (by bk) (by bk)
  have h52 : E = A := «lemma:layoffunique» B A E A (by bk) h48 h51
  have h53 : EE B A b p := by have hr := (show EE B E b p by bk); subst h52; exact hr
  have h54 : EE A F p q := by have hr := (show EE E F p q by bk); subst h52; exact hr
  have h58 : NE p b := by
    intro h55
    have h56 : CO p b q := Or.inl h55
    have h57 : NC p b q := «lemma:rightangleNC» p b q h21
    exact nc_co_false h57 h56
  have h65 : EE p b A B := («lemma:doublereverse» B A b p h53).1
  have h67 : EE b r A B := «lemma:congruencetransitive» b r p b A B (by bk) h65
  have h69 : EE b r B D := «lemma:congruencetransitive» b r A B B D h67 (by bk)
  have h72 : EE q r F D := «axiom:5-line» b r B D p q A F h69 (by bk) (by bk) (by bk) (by bk) h65
  have h75 : EE A F r q := «lemma:congruencetransitive» A F p q r q (by bk) (by bk)
  have h77 : EE A F F D := «lemma:congruencetransitive» A F q r F D (by bk) h72
  obtain ⟨v1_X, h82'⟩ := (show RR p b q by bk)
  have h82 : NE b q := h82'.2.2.2
  have h83 : NE B F := «axiom:nocollapse» b q B F h82 (by bk)
  have h84 : RR A B F := ⟨D, (show BE A B D by bk), (show EE A B D B by bk), (show EE A F D F by bk), h83⟩
  have h89 : EE B C B F := «lemma:congruencetransitive» B C b q B F (by bk) (by bk)
  have h90 : EE A C A F := «lemma:10.12» A B C F (by bk) h84 h89
  have h93 : RA B F F := «lemma:ray4» B F F (Or.inr (Or.inl (show F = F by bk))) h83
  have h94 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h95 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h98 : NC A B C := «lemma:rightangleNC» A B C (by bk)
  have h99 : EA A B C A B F := ⟨A, C, A, F, h95, h94, h95, h93, (show EE B A B A by bk), (show EE B C B F by bk), h90, h98⟩
  have h101 : EA A B C A B F := «lemma:equalanglestransitive» A B C A B C A B F (by bk) h99
  have h104 : RA b p p := «lemma:ray4» b p p (Or.inr (Or.inl (show p = p by bk))) (by bk)
  have h105 : RA b q q := «lemma:ray4» b q q (Or.inr (Or.inl (show q = q by bk))) h82
  have h106 : RA B F F := «lemma:ray4» B F F (Or.inr (Or.inl (show F = F by bk))) h83
  have h107 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h110 : NC A B F := «lemma:rightangleNC» A B F h84
  have h111 : EA A B F p b q := ⟨A, F, p, q, h107, h106, h104, h105, (show EE B A b p by bk), (show EE B F b q by bk), (show EE A F p q by bk), h110⟩
  have h112 : EA A B C p b q := «lemma:equalanglestransitive» A B C A B F p b q h101 h111
  have h115 : NC a b c := «lemma:rightangleNC» a b c h2
  have h116 : RA b p p := «lemma:ray4» b p p (Or.inr (Or.inl (show p = p by bk))) (by bk)
  have h117 : RA b q q := «lemma:ray4» b q q (Or.inr (Or.inl (show q = q by bk))) h82
  have h121 : EA a b c p b q := ⟨p, q, p, q, (show RA b a p by bk), (show RA b c q by bk), h116, h117, (show EE b p b p by bk), (show EE b q b q by bk), (show EE p q p q by bk), h115⟩
  have h123 : EA A B C a b c := «lemma:equalanglestransitive» A B C p b q a b c h112 (by bk)
  exact h123

end Euclid
