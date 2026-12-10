import EuclidLean.Basic
import EuclidLean.L_betweennesspreserved
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_differenceofparts
import EuclidLean.L_doublereverse
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_interior5
import EuclidLean.L_twolines
import EuclidLean.Prop01
import EuclidLean.Prop03

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:10» (A B : 𝕄) (h1 : NE A B) :
    ∃ X, (BE A X B) ∧ (EE X A X B) := by
  obtain ⟨C, h2⟩ := «proposition:01» A B h1
  have h3 : EL A B C := h2.1
  have h4 : TR A B C := h2.2
  have h5 : NC A B C := h4
  have h6 : (EE A B B C) ∧ (EE B C C A) := h3
  have h7 : EE B C C A := h6.2
  have h8 : EE A C C B := («lemma:doublereverse» B C C A h7).1
  have h9 : EE A C B C := («lemma:congruenceflip» A C C B h8).2.2
  have h13 : NE C B := by
    intro h10
    have h11 : CO A C B := Or.inr (Or.inr (Or.inl h10))
    have h12 : CO A B C := («lemma:collinearorder» A C B h11).2.2.2.1
    exact nc_co_false h5 h12
  obtain ⟨D, h14⟩ := «lemma:extension» C B A B h13 h1
  have h15 : EE B D A B := h14.2
  have h19 : NE C A := by
    intro h16
    have h17 : CO B C A := Or.inr (Or.inr (Or.inl h16))
    have h18 : CO A B C := («lemma:collinearorder» B C A h17).2.2.1
    exact nc_co_false h5 h18
  obtain ⟨E, h20⟩ := «lemma:extension» C A A B h19 h1
  have h21 : EE A E A B := h20.2
  have h22 : BE C B D := h14.1
  have h23 : BE C A E := h20.1
  have h24 : BE D B C := «axiom:betweennesssymmetry» C B D h22
  have h25 : BE E A C := «axiom:betweennesssymmetry» C A E h23
  have h41 : NC D C E := by
    have hf : (CO D C E) → False := by
      intro h26
      have h27 : CO C A E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23))))
      have h28 : CO C B D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22))))
      have h29 : CO E C D := («lemma:collinearorder» D C E h26).2.2.2.2
      have h30 : CO E C A := («lemma:collinearorder» C A E h27).2.2.1
      have h31 : NE C E := («lemma:betweennotequal» C A E h23).2.2
      have h32 : NE E C := «lemma:inequalitysymmetric» C E h31
      have h33 : CO C D A := «lemma:collinear4» E C D A h29 h30 h32
      have h34 : CO D C B := («lemma:collinearorder» C B D h28).2.2.1
      have h35 : CO D C A := («lemma:collinearorder» C D A h33).1
      have h36 : NE C D := («lemma:betweennotequal» C B D h22).2.2
      have h37 : NE D C := «lemma:inequalitysymmetric» C D h36
      have h38 : CO C B A := «lemma:collinear4» D C B A h34 h35 h37
      have h39 : CO A B C := («lemma:collinearorder» C B A h38).2.2.2.2
      have h40 : NC A B C := h5
      exact nc_co_false h40 h39
    exact nc_of_not_co hf
  obtain ⟨F, h42⟩ := «postulate:Pasch-inner» D B C E A h24 h25 h41
  have h43 : BE D F A := h42.1
  have h44 : BE E F B := h42.2
  have h45 : BE B F E := «axiom:betweennesssymmetry» E F B h44
  have h46 : BE A F D := «axiom:betweennesssymmetry» D F A h43
  have h47 : BE C B D := h14.1
  have h48 : NE C D := («lemma:betweennotequal» C B D h47).2.2
  have h49 : NE D C := «lemma:inequalitysymmetric» C D h48
  have h57 : NC A D C := by
    have hf : (CO A D C) → False := by
      intro h50
      have h51 : CO C B D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h47))))
      have h52 : CO D C A := («lemma:collinearorder» A D C h50).2.1
      have h53 : CO D C B := («lemma:collinearorder» C B D h51).2.2.1
      have h54 : CO C A B := «lemma:collinear4» D C A B h52 h53 h49
      have h55 : CO A B C := («lemma:collinearorder» C A B h54).2.1
      have h56 : NC A B C := h5
      exact nc_co_false h56 h55
    exact nc_of_not_co hf
  obtain ⟨M, h58⟩ := «postulate:Pasch-inner» A F D C B h46 h47 h57
  have h59 : BE A M B := h58.1
  have h60 : BE C M F := h58.2
  have h61 : EE C A C B := («lemma:congruenceflip» A C B C h9).1
  have h62 : EE A B A E := «lemma:congruencesymmetric» A E A B h21
  have h63 : EE B D A E := «lemma:congruencetransitive» B D A B A E h15 h62
  have h64 : EE A E B D := «lemma:congruencesymmetric» B D A E h63
  have h65 : EE A B B A := «cn:equalityreverse» A B
  have h66 : BE C A E := h20.1
  have h67 : BE C B D := h14.1
  have h68 : EE C B C A := «lemma:congruencesymmetric» C A C B h61
  have h69 : EE B E A D := «axiom:5-line» A E B D C B C A h64 h68 h65 h66 h67 h61
  have h70 : BE B F E := h45
  have h71 : EE B F B F := «cn:congruencereflexive» B F
  have h72 : LT B F B E := ⟨F, h70, h71⟩
  have h73 : EE A D B E := «lemma:congruencesymmetric» B E A D h69
  obtain ⟨G, h74⟩ := «proposition:03» B F B E A D h72 h73
  have h75 : BE A G D := h74.1
  have h76 : EE A G B F := h74.2
  have h77 : EE G D F E := «lemma:differenceofparts» A G B F D E h76 h73 h75 h70
  have h78 : EE E F D G := («lemma:doublereverse» G D F E h77).1
  have h79 : EE F B G A := («lemma:doublereverse» A G B F h76).1
  have h80 : EE A E B D := h64
  have h81 : EE E A D B := («lemma:congruenceflip» A E B D h80).1
  have h82 : EE B A A B := «cn:equalityreverse» B A
  have h83 : BE E F B := h42.2
  have h84 : BE D G A := «axiom:betweennesssymmetry» A G D h75
  have h85 : EE F A G B := «lemma:interior5» E F B D G A A B h83 h84 h78 h79 h81 h82
  have h86 : EE A F B G := («lemma:congruenceflip» F A G B h85).1
  have h87 : EE B D A E := h63
  have h88 : EE E D D E := «cn:equalityreverse» E D
  have h89 : EE F D G E := «lemma:interior5» E F B D G A D E h83 h84 h78 h79 h88 h87
  have h90 : BE A F D := h46
  have h91 : EE A F B G := h86
  have h92 : EE F D G E := h89
  have h93 : EE A D B E := h73
  have h94 : BE B G E := «lemma:betweennesspreserved» A F B G D E h91 h93 h92 h90
  have h95 : BE E G B := «axiom:betweennesssymmetry» B G E h94
  have h114 : NC A D E := by
    have hf : (CO A D E) → False := by
      intro h96
      have h97 : CO C A E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h66))))
      have h98 : CO A E D := («lemma:collinearorder» A D E h96).2.2.2.1
      have h99 : CO A E C := («lemma:collinearorder» C A E h97).2.1
      have h100 : NE A E := («lemma:betweennotequal» C A E h66).1
      have h101 : CO E D C := «lemma:collinear4» A E D C h98 h99 h100
      have h102 : CO E C D := («lemma:collinearorder» E D C h101).2.2.2.1
      have h103 : CO E C A := («lemma:collinearorder» A E C h99).2.1
      have h104 : NE C E := («lemma:betweennotequal» C A E h66).2.2
      have h105 : NE E C := «lemma:inequalitysymmetric» C E h104
      have h106 : CO C D A := «lemma:collinear4» E C D A h102 h103 h105
      have h107 : CO C B D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h67))))
      have h108 : CO D C A := («lemma:collinearorder» C D A h106).1
      have h109 : CO D C B := («lemma:collinearorder» C B D h107).2.2.1
      have h110 : NE C D := («lemma:betweennotequal» C B D h67).2.2
      have h111 : NE D C := «lemma:inequalitysymmetric» C D h110
      have h112 : CO C A B := «lemma:collinear4» D C A B h108 h109 h111
      have h113 : CO A B C := («lemma:collinearorder» C A B h112).2.1
      exact nc_co_false h5 h113
    exact nc_of_not_co hf
  have h123 : NC A D B := by
    have hf : (CO A D B) → False := by
      intro h115
      have h116 : CO D B A := («lemma:collinearorder» A D B h115).2.1
      have h117 : CO C B D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h67))))
      have h118 : CO D B C := («lemma:collinearorder» C B D h117).2.2.2.2
      have h119 : NE B D := («lemma:betweennotequal» C B D h67).1
      have h120 : NE D B := «lemma:inequalitysymmetric» B D h119
      have h121 : CO B A C := «lemma:collinear4» D B A C h116 h118 h120
      have h122 : CO A B C := («lemma:collinearorder» B A C h121).1
      exact nc_co_false h5 h122
    exact nc_of_not_co hf
  have h124 : CU A D E B G := ⟨h75, h95, h114, h123⟩
  have h125 : BE A F D := h46
  have h126 : BE E F B := h42.2
  have h127 : CU A D E B F := ⟨h125, h126, h114, h123⟩
  have h142 : NC D E B := by
    have hf : (CO D E B) → False := by
      intro h128
      have h129 : CO C B D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h67))))
      have h130 : CO D B C := («lemma:collinearorder» C B D h129).2.2.2.2
      have h131 : CO D B E := («lemma:collinearorder» D E B h128).2.2.2.1
      have h132 : NE B D := («lemma:betweennotequal» C B D h67).1
      have h133 : NE D B := «lemma:inequalitysymmetric» B D h132
      have h134 : CO B C E := «lemma:collinear4» D B C E h130 h131 h133
      have h135 : CO C A E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h66))))
      have h136 : CO E C A := («lemma:collinearorder» C A E h135).2.2.1
      have h137 : CO E C B := («lemma:collinearorder» B C E h134).2.2.2.2
      have h138 : NE C E := («lemma:betweennotequal» C A E h66).2.2
      have h139 : NE E C := «lemma:inequalitysymmetric» C E h138
      have h140 : CO C A B := «lemma:collinear4» E C A B h136 h137 h139
      have h141 : CO A B C := («lemma:collinearorder» C A B h140).2.1
      exact nc_co_false h5 h141
    exact nc_of_not_co hf
  have h143 : G = F := «lemma:twolines» A D E B G F h124 h127 h142
  have h144 : EE A G B F := h74.2
  have h145 : EE A F B F := by subst h143; exact h76
  have h146 : EE F A F B := («lemma:congruenceflip» A F B F h145).1
  have h147 : EE C M C M := «cn:congruencereflexive» C M
  have h148 : EE M F M F := «cn:congruencereflexive» M F
  have h149 : EE C A C B := h61
  have h150 : EE M A M B := «lemma:interior5» C M F C M F A B h60 h60 h147 h148 h149 h146
  have h151 : (BE A M B) ∧ (EE M A M B) := ⟨h59, h150⟩
  exact ⟨M, h151⟩

end Euclid
