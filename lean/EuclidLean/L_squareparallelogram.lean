import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_Euclid4
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennesspreserved
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_diagonalsbisect
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_extension
import EuclidLean.L_layoffunique
import EuclidLean.L_oppositesideflip
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.L_righttogether
import EuclidLean.Prop04
import EuclidLean.Prop46

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:squareparallelogram» (A B C D : 𝕄) (h1 : SQ A B C D) :
    PG A B C D := by
  have h2 : (EE A B C D) ∧ (EE A B B C) ∧ (EE A B D A) ∧ (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) := h1
  have h3 : EE A B D A := h2.2.2.1
  have h4 : RR D A B := h2.2.2.2.1
  have h5 : RR C D A := h2.2.2.2.2.2.2
  have h6 : NC D A B := «lemma:rightangleNC» D A B h4
  have h7 : NE D A := («lemma:NCdistinct» D A B h6).1
  obtain ⟨R, h8⟩ := «lemma:extension» D A D A h7 h7
  have h9 : BE D A R := h8.1
  have h10 : BE R A D := «axiom:betweennesssymmetry» D A R h9
  have h11 : NE A B := («lemma:NCdistinct» D A B h6).2.1
  have h12 : CO D A R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
  have h13 : A = A := «cn:equalityreflexive» A
  have h14 : CO D A A := Or.inr (Or.inr (Or.inl h13))
  have h15 : NE R A := («lemma:betweennotequal» R A D h10).2.1
  have h16 : NC R A B := «lemma:NChelper» D A B R A h6 h12 h14 h15
  have h17 : NC A B R := («lemma:NCorder» R A B h16).2.1
  obtain ⟨c, E, h18⟩ := «proposition:46» A B R h11 h17
  have h19 : SQ A B c E := h18.1
  have h20 : OS E A B R := h18.2.1
  have h21 : PG A B c E := h18.2.2
  have h22 : (EE A B c E) ∧ (EE A B B c) ∧ (EE A B E A) ∧ (RR E A B) ∧ (RR A B c) ∧ (RR B c E) ∧ (RR c E A) := h19
  have h23 : RR E A B := h22.2.2.2.1
  have h24 : RR c E A := h22.2.2.2.2.2.2
  have h25 : RR D A B := h2.2.2.2.1
  have h26 : CO R A D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
  have h27 : CO D A R := («lemma:collinearorder» R A D h26).2.2.2.2
  have h28 : RR R A B := «lemma:collinearright» D A B R h25 h27 h15
  have h29 : RR B A R := «lemma:8.2» R A B h28
  have h30 : OS E B A R := «lemma:oppositesideflip» E A B R h20
  have h31 : BE E A R := («lemma:righttogether» E A B R h23 h29 h30).2
  have h32 : BE R A E := «axiom:betweennesssymmetry» E A R h31
  have h33 : RA A D E := ⟨R, h32, h10⟩
  have h34 : EE A B E A := h19.2.2.1
  have h35 : EE E A A B := «lemma:congruencesymmetric» A B E A h34
  have h36 : EE E A D A := «lemma:congruencetransitive» E A A B D A h35 h3
  have h37 : EE A E A D := («lemma:congruenceflip» E A D A h36).1
  have h38 : NE A D := («lemma:betweennotequal» R A D h10).1
  have h39 : D = D := «cn:equalityreflexive» D
  have h40 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl h39)) h38
  have h41 : E = D := «lemma:layoffunique» A D E D h33 h40 h37
  have h42 : PG A B c D := by subst h41; exact h21
  have h43 : EE A B C D := h1.1
  have h44 : SQ A B c D := by subst h41; exact h19
  have h45 : EE A B c D := h44.1
  have h46 : EE c D A B := «lemma:congruencesymmetric» A B c D h45
  have h47 : EE c D C D := «lemma:congruencetransitive» c D A B C D h46 h43
  have h48 : EE A B B C := h1.2.1
  have h49 : EE A B B c := h44.2.1
  have h50 : EE B c A B := «lemma:congruencesymmetric» A B B c h49
  have h51 : EE B c B C := «lemma:congruencetransitive» B c A B B C h50 h48
  have h52 : EE c B C B := («lemma:congruenceflip» B c B C h51).1
  have h53 : RR B C D := h1.2.2.2.2.2.1
  have h54 : RR B c D := h44.2.2.2.2.2.1
  have h55 : EA B c D B C D := «lemma:Euclid4» B c D B C D h54 h53
  have h56 : (EE B D B D) ∧ (EA c B D C B D) ∧ (EA c D B C D B) := «proposition:04» c B C B D D h52 h47 h55
  have h57 : EA c D B C D B := h56.2.2
  obtain ⟨m, h58⟩ := «lemma:diagonalsbisect» A B c D h42
  have h59 : MI A m c := h58.1
  have h60 : MI B m D := h58.2
  have h61 : (BE A m c) ∧ (EE A m m c) := h59
  have h62 : (BE B m D) ∧ (EE B m m D) := h60
  have h63 : BE A m c := h61.1
  have h64 : BE B m D := h62.1
  have h65 : EE c D C D := h47
  have h66 : EA C D B c D B := «lemma:equalanglessymmetric» c D B C D B h57
  have h67 : EE D m D m := «cn:congruencereflexive» D m
  have h68 : EE D c D C := («lemma:congruenceflip» c D C D h65).1
  have h69 : NC C D A := «lemma:rightangleNC» C D A h5
  have h70 : RR c D A := by subst h41; exact h24
  have h71 : NC c D A := «lemma:rightangleNC» c D A h70
  have h72 : NC A c D := («lemma:NCorder» c D A h71).2.2.1
  have h73 : c = c := «cn:equalityreflexive» c
  have h74 : CO A c c := Or.inr (Or.inr (Or.inl h73))
  have h75 : CO A m c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h63))))
  have h76 : CO A c m := («lemma:collinearorder» A m c h75).2.2.2.1
  have h77 : NE m c := («lemma:betweennotequal» A m c h63).1
  have h78 : NC m c D := «lemma:NChelper» A c D m c h72 h76 h74 h77
  have h79 : NC c D m := («lemma:NCorder» m c D h78).2.1
  have h88 : NC C D m := by
    have hf : (CO C D m) → False := by
      intro h80
      have h81 : CO B m D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h64))))
      have h82 : CO m D B := («lemma:collinearorder» B m D h81).2.1
      have h83 : CO m D C := («lemma:collinearorder» C D m h80).2.2.2.2
      have h84 : NE m D := («lemma:betweennotequal» B m D h64).1
      have h85 : CO D B C := «lemma:collinear4» m D B C h82 h83 h84
      have h86 : CO B C D := («lemma:collinearorder» D B C h85).2.1
      have h87 : NC B C D := «lemma:rightangleNC» B C D h53
      exact nc_co_false h87 h86
    exact nc_of_not_co hf
  have h89 : EE D c D C := h68
  have h90 : EA c D B C D B := «lemma:equalanglessymmetric» C D B c D B h66
  have h91 : BE D m B := «axiom:betweennesssymmetry» B m D h64
  have h92 : NE D B := («lemma:betweennotequal» D m B h91).2.2
  have h93 : RA D B m := «lemma:ray4» D m B (Or.inl h91) h92
  have h94 : C = C := «cn:equalityreflexive» C
  have h95 : NE D C := («lemma:NCdistinct» C D m h88).2.2.2.1
  have h96 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl h94)) h95
  have h97 : EA c D B C D m := «lemma:equalangleshelper» c D B C D B C m h90 h96 h93
  have h98 : EA C D m c D B := «lemma:equalanglessymmetric» c D B C D m h97
  have h99 : c = c := «cn:equalityreflexive» c
  have h100 : NE D c := («lemma:NCdistinct» c D m h79).2.2.2.1
  have h101 : RA D c c := «lemma:ray4» D c c (Or.inr (Or.inl h99)) h100
  have h102 : EA C D m c D m := «lemma:equalangleshelper» C D m c D B c m h98 h101 h93
  have h103 : EA c D m C D m := «lemma:equalanglessymmetric» C D m c D m h102
  have h104 : EE c m C m := («proposition:04» D c D C m m h89 h67 h103).1
  have h105 : EE m c m C := («lemma:congruenceflip» c m C m h104).1
  have h106 : EE A m A m := «cn:congruencereflexive» A m
  have h107 : EE D A D A := «cn:congruencereflexive» D A
  have h108 : RR c D A := h70
  have h109 : RR A D c := «lemma:8.2» c D A h108
  have h110 : RR A D C := «lemma:8.2» C D A h5
  have h111 : EA A D C A D c := «lemma:Euclid4» A D C A D c h110 h109
  have h112 : EE D C D c := «lemma:congruencesymmetric» D c D C h89
  have h113 : EE A C A c := («proposition:04» D A D A C c h107 h112 h111).1
  have h114 : EE A c A C := «lemma:congruencesymmetric» A C A c h113
  have h115 : BE A m c := h61.1
  have h116 : BE A m C := «lemma:betweennesspreserved» A m A m c C h106 h114 h105 h115
  have h117 : NE A m := («lemma:betweennotequal» A m C h116).2.1
  have h118 : RA A m c := «lemma:ray4» A c m (Or.inr (Or.inr (h115))) h117
  have h119 : RA A m C := «lemma:ray4» A C m (Or.inr (Or.inr (h116))) h117
  have h120 : c = C := «lemma:layoffunique» A m c C h118 h119 h114
  have h121 : PG A B C D := by subst h120; exact h42
  exact h121

end Euclid
