import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_NCdistinct
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_erectedperpendicularunique
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray1
import EuclidLean.L_rightangleNC
import EuclidLean.L_samesidecollinear
import EuclidLean.L_samesidesymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.01» (J G P Q A B D C E F : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : NE A B) (h5 : MI A D B) (h6 : ON C J) (h7 : ON E J) (h8 : PA C E A B D) (h9 : SS C G A B) (h10 : MI C F E) (h11 : BE C D E) :
    G = F := by
  have h12 : (BE A D B) ∧ (EE A D D B) := h5
  have h13 : BE A D B := h12.1
  have h14 : EE A D D B := h12.2
  have h15 : (BE C F E) ∧ (EE C F F E) := h10
  have h16 : BE C F E := h15.1
  have h17 : EE C F F E := h15.2
  have h18 : EE C F E F := («lemma:congruenceflip» C F F E h17).2.2
  have h19 : BE E F C := «axiom:betweennesssymmetry» C F E h16
  have h20 : EE E F C F := «lemma:congruencesymmetric» C F E F h18
  have h21 : EE A D B D := («lemma:congruenceflip» A D D B h14).2.2
  have h22 : EE B D A D := «lemma:congruencesymmetric» A D B D h21
  have h23 : EE G A P Q := «axiom:circle-center-radius» J G P Q A h1 h2
  have h24 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h3
  have h25 : EE G E P Q := «axiom:circle-center-radius» J G P Q E h1 h7
  have h26 : EE G A P Q := «axiom:circle-center-radius» J G P Q A h1 h2
  have h27 : EE P Q G B := «lemma:congruencesymmetric» G B P Q h24
  have h28 : EE G A G B := «lemma:congruencetransitive» G A P Q G B h26 h27
  have h29 : EE A G B G := («lemma:congruenceflip» G A G B h28).1
  have h30 : EE B G A G := «lemma:congruencesymmetric» A G B G h29
  have h31 : BE B D A := «axiom:betweennesssymmetry» A D B h13
  have h32 : EE D B A D := «lemma:congruencesymmetric» A D D B h14
  have h33 : EE B D A D := («lemma:congruenceflip» D B A D h32).2.1
  have h34 : EE P Q G B := h27
  have h35 : EE G A G B := «lemma:congruencetransitive» G A P Q G B h26 h34
  have h36 : EE A G B G := («lemma:congruenceflip» G A G B h35).1
  obtain ⟨H, h37⟩ := id h8
  have h38 : CO A B D := h37.2.1
  have h39 : CO A B H := h37.2.2.1
  have h40 : RR H D C := h37.2.2.2
  have h41 : EE G C P Q := «axiom:circle-center-radius» J G P Q C h1 h6
  have h42 : EE G E P Q := «axiom:circle-center-radius» J G P Q E h1 h7
  have h43 : EE P Q G E := «lemma:congruencesymmetric» G E P Q h42
  have h44 : EE G C G E := «lemma:congruencetransitive» G C P Q G E h41 h43
  have h45 : EE G E G C := «lemma:congruencesymmetric» G C G E h44
  have h46 : EE E G G C := («lemma:congruenceflip» G E G C h45).2.1
  have h47 : RR C D H := «lemma:8.2» H D C h40
  obtain ⟨v1_X, h48'⟩ := id h47
  have h48 : NE D H := h48'.2.2.2
  have h49 : NE H D := «lemma:inequalitysymmetric» D H h48
  have h50 : NE A B := («lemma:betweennotequal» A D B h13).2.2
  have h51 : CO B D H := «lemma:collinear4» A B D H h38 h39 h50
  have h52 : CO H D B := («lemma:collinearorder» B D H h51).2.2.2.2
  have h53 : NE D B := («lemma:betweennotequal» A D B h13).1
  have h54 : NE B D := «lemma:inequalitysymmetric» D B h53
  have h55 : RR B D C := «lemma:collinearright» H D C B h40 h52 h54
  have h69 : NE D G := by
    intro h56
    have h57 : SS C G A B := h9
    have h58 : SS C D A B := by subst h56; exact h9
    have h59 : SS D C A B := («lemma:samesidesymmetric» C D A B h58).1
    have h60 : BE C D E := h11
    have h61 : CO A D B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))
    have h62 : CO A B D := («lemma:collinearorder» A D B h61).2.2.2.1
    obtain ⟨v2_X, v3_U, v4_V, h63'⟩ := id h58
    have h63 : NC A B C := h63'.2.2.2.2.1
    have h64 : OS C A B E := ⟨D, h60, h62, h63⟩
    have h65 : OS D A B E := «lemma:planeseparation» D C A B E h59 h64
    obtain ⟨v5_X, h66'⟩ := id h65
    have h66 : NC A B D := h66'.2.2
    have h67 : CO A D B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))
    have h68 : CO A B D := («lemma:collinearorder» A D B h67).2.2.2.1
    exact nc_co_false h66 h68
  have h70 : RR B D G := ⟨A, h31, h33, h30, h69⟩
  have h71 : RR B D C := h55
  have h72 : SS C G B A := («lemma:samesidesymmetric» C G A B h9).2.1
  have h73 : CO A D B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))
  have h74 : CO B A D := («lemma:collinearorder» A B D h38).1
  have h75 : NE D B := («lemma:betweennotequal» A D B h13).1
  have h76 : NE B D := «lemma:inequalitysymmetric» D B h75
  have h77 : SS C G B D := «lemma:samesidecollinear» C G B A D h72 h74 h76
  have h78 : SS G C B D := («lemma:samesidesymmetric» C G B D h77).1
  have h79 : RA D G C := «lemma:erectedperpendicularunique» B D G C h70 h71 h78
  have h80 : (BE D C G) ∨ (G = C) ∨ (BE D G C) := «lemma:ray1» D G C h79
  have h94 : CO C D G := by
    rcases h80 with h82 | h86 | h90
    · have h83 : CO D C G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h82))))
      have h84 : CO C D G := («lemma:collinearorder» D C G h83).1
      exact h84
    · have h87 : CO G C D := Or.inl h86
      have h88 : CO C D G := («lemma:collinearorder» G C D h87).2.1
      exact h88
    · have h91 : CO D G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h90))))
      have h92 : CO C D G := («lemma:collinearorder» D G C h91).2.2.1
      exact h92
  have h95 : CO C E D := h37.1
  have h96 : CO C D E := («lemma:collinearorder» C E D h95).2.2.2.1
  have h97 : NC H D C := «lemma:rightangleNC» H D C h40
  have h98 : NE C D := («lemma:NCdistinct» H D C h97).2.2.2.2.1
  have h99 : CO D G E := «lemma:collinear4» C D G E h94 h96 h98
  have h100 : CO D E G := («lemma:collinearorder» D G E h99).2.2.2.1
  have h101 : CO C F E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16))))
  have h102 : CO C E F := («lemma:collinearorder» C F E h101).2.2.2.1
  have h103 : CO C E D := h37.1
  have h104 : NE C E := («lemma:betweennotequal» C F E h16).2.2
  have h105 : CO E F D := «lemma:collinear4» C E F D h102 h103 h104
  have h106 : CO D E F := («lemma:collinearorder» E F D h105).2.2.1
  have h121 : CO E F G := by
    have hor : (NE D E) ∨ (D = E) := Classical.byCases (fun h : NE D E => Or.inl h) (fun h => Or.inr (Classical.byContradiction h))
    rcases hor with h108 | h112
    · have h109 : CO E G F := «lemma:collinear4» D E G F h100 h106 h108
      have h110 : CO E F G := («lemma:collinearorder» E G F h109).2.2.2.1
      exact h110
    · have h113 : CO C D G := h94
      have h114 : CO C E G := by subst h112; exact h94
      have h115 : CO C F E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16))))
      have h116 : CO C E F := («lemma:collinearorder» C F E h115).2.2.2.1
      have h117 : NE C E := («lemma:betweennotequal» C F E h16).2.2
      have h118 : CO E G F := «lemma:collinear4» C E G F h114 h116 h117
      have h119 : CO E F G := («lemma:collinearorder» E G F h118).2.2.2.1
      exact h119
  have h122 : RR G D B := «lemma:8.2» B D G h70
  have h123 : RR B D C := «lemma:collinearright» H D C B h40 h52 h76
  have h124 : RR C D B := «lemma:8.2» B D C h123
  have h136 : G = F := by
    have hf : (NE G F) → False := by
      intro h125
      have h126 : BE E F C := h19
      have h127 : EE E F C F := h20
      have h128 : EE G E P Q := h25
      have h129 : EE G C P Q := h41
      have h130 : EE P Q G C := «lemma:congruencesymmetric» G C P Q h129
      have h131 : EE G E G C := «lemma:congruencetransitive» G E P Q G C h128 h130
      have h132 : EE E G C G := («lemma:congruenceflip» G E G C h131).1
      have h133 : NE F G := «lemma:inequalitysymmetric» G F h125
      have h134 : RR E F G := ⟨C, h126, h127, h132, h133⟩
      have h135 : NC E F G := «lemma:rightangleNC» E F G h134
      exact nc_co_false h135 h121
    exact Classical.byContradiction hf
  exact h136

end Euclid
