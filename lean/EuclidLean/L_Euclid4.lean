import EuclidLean.Basic
import EuclidLean.L_10_12
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_TGflip
import EuclidLean.L_TGsymmetric
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_doublereverse
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_layoffunique
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.Prop20
import EuclidLean.Prop22

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:Euclid4» (A B C a b c : 𝕄) (h1 : RR A B C) (h2 : RR a b c) :
    EA A B C a b c := by
  obtain ⟨D, h3⟩ := id h1
  have h4 : BE A B D := h3.1
  have h5 : EE A B D B := h3.2.1
  have h6 : NE B C := h3.2.2.2
  obtain ⟨d, h7⟩ := id h2
  have h8 : BE a b d := h7.1
  have h9 : NE b c := h7.2.2.2
  have h10 : NE a b := («lemma:betweennotequal» a b d h8).2.1
  have h11 : NE b a := «lemma:inequalitysymmetric» a b h10
  have h12 : NE A B := («lemma:betweennotequal» A B D h4).2.1
  have h13 : NE B A := «lemma:inequalitysymmetric» A B h12
  obtain ⟨p, h14⟩ := «lemma:layoff» b a B A h11 h13
  have h15 : RA b a p := h14.1
  obtain ⟨q, h16⟩ := «lemma:layoff» b c B C h9 h6
  have h17 : RA b c q := h16.1
  have h18 : RR a b q := «lemma:8.3» a b c q h2 h17
  have h19 : RR q b a := «lemma:8.2» a b q h18
  have h20 : RR q b p := «lemma:8.3» q b a p h19 h15
  have h21 : RR p b q := «lemma:8.2» q b p h20
  obtain ⟨r, h22⟩ := id h21
  have h23 : EE p b r b := h22.2.1
  have h24 : NC p b q := «lemma:rightangleNC» p b q h21
  have h27 : NC b q p := by
    have hf : (CO b q p) → False := by
      intro h25
      have h26 : CO p b q := («lemma:collinearorder» b q p h25).2.2.1
      exact nc_co_false h24 h26
    exact nc_of_not_co hf
  have h30 : NC q p b := by
    have hf : (CO q p b) → False := by
      intro h28
      have h29 : CO p b q := («lemma:collinearorder» q p b h28).2.1
      exact nc_co_false h24 h29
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
  obtain ⟨E, F, h42⟩ := «proposition:22» b q b p p q B A h38 h41 h34 h13
  have h43 : EE B E b p := h42.1
  have h44 : EE B F b q := h42.2.1
  have h45 : EE E F p q := h42.2.2.1
  have h46 : RA B A E := h42.2.2.2.1
  have h47 : A = A := «cn:equalityreflexive» A
  have h48 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h47)) h13
  have h49 : EE B E b p := h42.1
  have h50 : EE b p B A := h14.2
  have h51 : EE B E B A := «lemma:congruencetransitive» B E b p B A h49 h50
  have h52 : E = A := «lemma:layoffunique» B A E A h46 h48 h51
  have h53 : EE B A b p := by subst h52; exact h43
  have h54 : EE A F p q := by subst h52; exact h45
  have h58 : NE p b := by
    intro h55
    have h56 : CO p b q := Or.inl h55
    have h57 : NC p b q := «lemma:rightangleNC» p b q h21
    exact nc_co_false h57 h56
  have h59 : BE p b r := h22.1
  have h60 : EE r b p b := «lemma:congruencesymmetric» p b r b h23
  have h61 : EE b r p b := («lemma:congruenceflip» r b p b h60).2.1
  have h62 : NE b p := «lemma:inequalitysymmetric» p b h58
  have h63 : BE A B D := h3.1
  have h64 : EE p b b r := «lemma:congruencesymmetric» b r p b h61
  have h65 : EE p b A B := («lemma:doublereverse» B A b p h53).1
  have h66 : EE b r p b := «lemma:congruencesymmetric» p b b r h64
  have h67 : EE b r A B := «lemma:congruencetransitive» b r p b A B h66 h65
  have h68 : EE A B B D := («lemma:congruenceflip» A B D B h5).2.2
  have h69 : EE b r B D := «lemma:congruencetransitive» b r A B B D h67 h68
  have h70 : EE b q B F := «lemma:congruencesymmetric» B F b q h44
  have h71 : EE p q A F := «lemma:congruencesymmetric» A F p q h54
  have h72 : EE q r F D := «axiom:5-line» b r B D p q A F h69 h71 h70 h59 h63 h65
  have h73 : EE A F p q := h54
  have h74 : EE p q r q := h22.2.2.1
  have h75 : EE A F r q := «lemma:congruencetransitive» A F p q r q h73 h74
  have h76 : EE A F q r := («lemma:congruenceflip» A F r q h75).2.2
  have h77 : EE A F F D := «lemma:congruencetransitive» A F q r F D h76 h72
  have h78 : EE A F D F := («lemma:congruenceflip» A F F D h77).2.2
  have h79 : BE A B D := h3.1
  have h80 : EE A B D B := h3.2.1
  have h81 : RR p b q := h21
  obtain ⟨v1_X, h82'⟩ := id h81
  have h82 : NE b q := h82'.2.2.2
  have h83 : NE B F := «axiom:nocollapse» b q B F h82 h70
  have h84 : RR A B F := ⟨D, h79, h80, h78, h83⟩
  have h85 : RR A B C := h1
  have h86 : EE b q B F := «lemma:congruencesymmetric» B F b q h44
  have h87 : EE b q B C := h16.2
  have h88 : EE B C b q := «lemma:congruencesymmetric» b q B C h87
  have h89 : EE B C B F := «lemma:congruencetransitive» B C b q B F h88 h86
  have h90 : EE A C A F := «lemma:10.12» A B C F h85 h84 h89
  have h91 : F = F := «cn:equalityreflexive» F
  have h92 : C = C := «cn:equalityreflexive» C
  have h93 : RA B F F := «lemma:ray4» B F F (Or.inr (Or.inl h91)) h83
  have h94 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h92)) h6
  have h95 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h47)) h13
  have h96 : EE B A B A := «cn:congruencereflexive» B A
  have h97 : EE B C B F := h89
  have h98 : NC A B C := «lemma:rightangleNC» A B C h85
  have h99 : EA A B C A B F := ⟨A, C, A, F, h95, h94, h95, h93, h96, h97, h90, h98⟩
  have h100 : EA A B C A B C := «lemma:equalanglesreflexive» A B C h98
  have h101 : EA A B C A B F := «lemma:equalanglestransitive» A B C A B C A B F h100 h99
  have h102 : p = p := «cn:equalityreflexive» p
  have h103 : q = q := «cn:equalityreflexive» q
  have h104 : RA b p p := «lemma:ray4» b p p (Or.inr (Or.inl h102)) h62
  have h105 : RA b q q := «lemma:ray4» b q q (Or.inr (Or.inl h103)) h82
  have h106 : RA B F F := «lemma:ray4» B F F (Or.inr (Or.inl h91)) h83
  have h107 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h47)) h13
  have h108 : EE B A b p := «lemma:congruencesymmetric» b p B A h50
  have h109 : EE B F b q := h42.2.1
  have h110 : NC A B F := «lemma:rightangleNC» A B F h84
  have h111 : EA A B F p b q := ⟨A, F, p, q, h107, h106, h104, h105, h108, h109, h73, h110⟩
  have h112 : EA A B C p b q := «lemma:equalanglestransitive» A B C A B F p b q h101 h111
  have h113 : RA b a p := h14.1
  have h114 : RA b c q := h16.1
  have h115 : NC a b c := «lemma:rightangleNC» a b c h2
  have h116 : RA b p p := «lemma:ray4» b p p (Or.inr (Or.inl h102)) h62
  have h117 : RA b q q := «lemma:ray4» b q q (Or.inr (Or.inl h103)) h82
  have h118 : EE b p b p := «cn:congruencereflexive» b p
  have h119 : EE b q b q := «cn:congruencereflexive» b q
  have h120 : EE p q p q := «cn:congruencereflexive» p q
  have h121 : EA a b c p b q := ⟨p, q, p, q, h113, h114, h116, h117, h118, h119, h120, h115⟩
  have h122 : EA p b q a b c := «lemma:equalanglessymmetric» a b c p b q h121
  have h123 : EA A B C a b c := «lemma:equalanglestransitive» A B C p b q a b c h112 h122
  exact h123

end Euclid
