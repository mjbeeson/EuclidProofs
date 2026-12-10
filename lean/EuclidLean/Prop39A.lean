import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel2
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_ray1
import EuclidLean.L_ray3
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.Prop04
import EuclidLean.Prop10
import EuclidLean.Prop15
import EuclidLean.Prop27B
import EuclidLean.Prop37

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:39A» (A B C D M : 𝕄) (h1 : TR A B C) (h2 : ET A B C D B C) (h3 : BE A M C) (h4 : RA B D M) :
    PR A D B C := by
  have h5 : NC A B C := h1
  have h6 : NE A B := («lemma:NCdistinct» A B C h5).1
  obtain ⟨m, h7⟩ := «proposition:10» A B h6
  have h8 : BE A m B := h7.1
  have h9 : EE m A m B := h7.2
  have h10 : CO A m B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
  have h11 : CO A B m := («lemma:collinearorder» A m B h10).2.2.2.1
  have h12 : A = A := «cn:equalityreflexive» A
  have h13 : CO A B A := Or.inr (Or.inl h12)
  have h14 : NE A m := («lemma:betweennotequal» A m B h8).2.1
  have h15 : NC A m C := «lemma:NChelper» A B C A m h5 h13 h11 h14
  have h16 : NE m C := («lemma:NCdistinct» A m C h15).2.1
  have h17 : NE C m := «lemma:inequalitysymmetric» m C h16
  obtain ⟨H, h18⟩ := «lemma:extension» C m m C h17 h16
  have h19 : BE C m H := h18.1
  have h20 : EE m H m C := h18.2
  have h21 : BE B m A := «axiom:betweennesssymmetry» A m B h8
  have h22 : BE C M A := «axiom:betweennesssymmetry» A M C h3
  have h23 : EE m B m A := «lemma:congruencesymmetric» m A m B h9
  have h24 : EE B m A m := («lemma:congruenceflip» m B m A h23).1
  have h25 : EE m C m H := «lemma:congruencesymmetric» m H m C h20
  have h41 : NC B A H := by
    have hf : (CO B A H) → False := by
      intro h26
      have h27 : CO A m B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
      have h28 : CO B A m := («lemma:collinearorder» A B m h11).1
      have h29 : NE B A := «lemma:inequalitysymmetric» A B h6
      have h30 : CO A H m := «lemma:collinear4» B A H m h26 h28 h29
      have h31 : CO H m A := («lemma:collinearorder» A H m h30).2.1
      have h32 : CO C m H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19))))
      have h33 : CO H m C := («lemma:collinearorder» C m H h32).2.2.2.2
      have h34 : NE m H := («lemma:betweennotequal» C m H h19).1
      have h35 : NE H m := «lemma:inequalitysymmetric» m H h34
      have h36 : CO m A C := «lemma:collinear4» H m A C h31 h33 h35
      have h37 : CO m A B := («lemma:collinearorder» A m B h27).1
      have h38 : NE A m := («lemma:betweennotequal» A m B h8).2.1
      have h39 : NE m A := «lemma:inequalitysymmetric» A m h38
      have h40 : CO A B C := «lemma:collinear4» m A B C h37 h36 h39
      exact nc_co_false h5 h40
    exact nc_of_not_co hf
  obtain ⟨E, h42⟩ := «postulate:Euclid5» C m H B A M h19 h21 h22 h24 h25 h41
  have h43 : BE H A E := h42.2
  have h44 : BE H m C := «axiom:betweennesssymmetry» C m H h19
  have h45 : CO C m H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19))))
  have h46 : CO m C H := («lemma:collinearorder» C m H h45).1
  have h47 : m = m := «cn:equalityreflexive» m
  have h48 : CO m C m := Or.inr (Or.inl h47)
  have h49 : NC m C A := («lemma:NCorder» A m C h15).2.1
  have h50 : NE m H := («lemma:betweennotequal» C m H h19).1
  have h51 : NC m H A := «lemma:NChelper» m C A m H h49 h48 h46 h50
  have h52 : NC A m H := («lemma:NCorder» m H A h51).2.2.1
  have h53 : EA A m H C m B := («proposition:15» A m B H C h8 h44 h52).1
  have h54 : NC H m A := («lemma:NCorder» m H A h51).1
  have h55 : CO A m B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
  have h56 : CO A B m := («lemma:collinearorder» A m B h55).2.2.2.1
  have h57 : B = B := «cn:equalityreflexive» B
  have h58 : CO A B B := Or.inr (Or.inr (Or.inl h57))
  have h59 : NE m B := («lemma:betweennotequal» A m B h8).1
  have h60 : NC m B C := «lemma:NChelper» A B C m B h5 h56 h58 h59
  have h61 : EA H m A A m H := «lemma:ABCequalsCBA» H m A h54
  have h62 : EA H m A C m B := «lemma:equalanglestransitive» H m A A m H C m B h61 h53
  have h63 : EE m H m C := h18.2
  have h64 : EE m B m A := h23
  have h65 : EE m A m B := «lemma:congruencesymmetric» m B m A h64
  have h66 : EA m H A m C B := («proposition:04» m H m C A B h63 h65 h62).2.1
  have h67 : B = B := «cn:equalityreflexive» B
  have h68 : NE B C := («lemma:NCdistinct» m B C h60).2.1
  have h69 : NE C B := «lemma:inequalitysymmetric» B C h68
  have h70 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl h67)) h69
  have h71 : RA C m H := «lemma:ray4» C H m (Or.inr (Or.inr (h19))) h17
  have h72 : EA m H A H C B := «lemma:equalangleshelper» m H A m C B H B h66 h71 h70
  have h73 : EA H C B m H A := «lemma:equalanglessymmetric» m H A H C B h72
  have h74 : A = A := «cn:equalityreflexive» A
  have h75 : NE H A := («lemma:NCdistinct» m H A h51).2.1
  have h76 : RA H A A := «lemma:ray4» H A A (Or.inr (Or.inl h74)) h75
  have h77 : BE H m C := «axiom:betweennesssymmetry» C m H h19
  have h78 : NE H m := («lemma:betweennotequal» H m C h77).2.1
  have h79 : RA H m C := «lemma:ray4» H C m (Or.inr (Or.inr (h77))) h78
  have h80 : EA H C B C H A := «lemma:equalangleshelper» H C B m H A C A h73 h79 h76
  have h81 : EA C H A H C B := «lemma:equalanglessymmetric» H C B C H A h80
  have h82 : EA A H C B C H := «lemma:equalanglesflip» C H A H C B h81
  have h83 : NC B C H := «lemma:equalanglesNC» A H C B C H h82
  have h84 : EA B C H H C B := «lemma:ABCequalsCBA» B C H h83
  have h85 : EA A H C H C B := «lemma:equalanglestransitive» A H C B C H H C B h82 h84
  have h86 : CO C m H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19))))
  have h87 : CO H C m := («lemma:collinearorder» C m H h86).2.2.1
  have h88 : CO H m C := («lemma:collinearorder» m C H h46).2.2.1
  have h89 : H = H := «cn:equalityreflexive» H
  have h90 : CO H m H := Or.inr (Or.inl h89)
  have h91 : NC H m A := h54
  have h92 : NE H C := («lemma:betweennotequal» H m C h77).2.2
  have h93 : NC H C A := «lemma:NChelper» H m A H C h91 h90 h88 h92
  have h94 : OS A H C B := ⟨m, h8, h87, h93⟩
  have h95 : PR A H C B := «proposition:27B» A H C B h85 h94
  have h96 : CO H A E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h43))))
  have h97 : CO A H E := («lemma:collinearorder» H A E h96).1
  have h98 : CO A H A := Or.inr (Or.inl h74)
  have h99 : NE A E := («lemma:betweennotequal» H A E h43).1
  have h100 : PR C B A H := «lemma:parallelsymmetric» A H C B h95
  have h101 : PR C B A E := «lemma:collinearparallel2» C B A H A E h100 h98 h97 h99
  have h102 : PR A E C B := «lemma:parallelsymmetric» C B A E h101
  have h103 : PR A E B C := («lemma:parallelflip» A E C B h102).2.1
  have h104 : ET A B C E B C := «proposition:37» A E B C h103
  have h105 : ET D B C A B C := «axiom:ETsymmetric» A B C D B C h2
  have h106 : ET D B C E B C := «axiom:ETtransitive» D B C A B C E B C h105 h104
  have h107 : RA B D M := h4
  have h108 : RA B M D := «lemma:ray5» B D M h107
  have h109 : BE B M E := h42.1
  have h110 : NE B M := («lemma:betweennotequal» B M E h109).2.1
  have h111 : RA B M E := «lemma:ray4» B E M (Or.inr (Or.inr (h109))) h110
  have h112 : RA B D E := «lemma:ray3» B M D E h108 h111
  have h113 : (BE B E D) ∨ (D = E) ∨ (BE B D E) := «lemma:ray1» B D E h112
  have h129 : PR A D B C := by
    rcases h113 with h115 | h120 | h123
    · have h118 : PR A D B C := by
        have hf : (¬(PR A D B C)) → False := by
          intro h116
          have h117 : ¬(ET D B C E B C) := «axiom:deZolt1» B E D C h115
          exact h117 h106
        exact Classical.byContradiction hf
      exact h118
    · have h121 : PR A D B C := by subst h120; exact h103
      exact h121
    · have h127 : PR A D B C := by
        have hf : (¬(PR A D B C)) → False := by
          intro h124
          have h125 : ¬(ET E B C D B C) := «axiom:deZolt1» B D E C h123
          have h126 : ET E B C D B C := «axiom:ETsymmetric» D B C E B C h106
          exact h125 h126
        exact Classical.byContradiction hf
      exact h127
  exact h129

end Euclid
