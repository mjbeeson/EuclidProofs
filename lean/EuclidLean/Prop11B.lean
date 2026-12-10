import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_betweennesspreserved
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_notperp
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_pointreflectionisometry
import EuclidLean.L_rightangleNC
import EuclidLean.L_rightreverse
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop10
import EuclidLean.Prop12

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:11B» (A C B P : 𝕄) (h1 : BE A C B) (h2 : NC A B P) :
    ∃ X, (RR A C X) ∧ (OS X A B P) := by
  obtain ⟨M, h3⟩ := «lemma:notperp» A C B P h1 h2
  have h4 : NC A B M := h3.1
  have h5 : NE A B := («lemma:betweennotequal» A C B h1).2.2
  obtain ⟨Q, h6⟩ := «proposition:12» A B M h5 h4
  obtain ⟨E, h7⟩ := id h6
  have h8 : CO A B Q := h7.2.1
  have h9 : RR E Q M := h7.2.2.2
  have h14 : NE M Q := by
    intro h10
    have h11 : CO A B Q := h7.2.1
    have h12 : CO A B M := by subst h10; exact h8
    have h13 : NC A B M := h3.1
    exact nc_co_false h13 h12
  have h15 : NE Q M := «lemma:inequalitysymmetric» M Q h14
  have h16 : CO A B C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h1)))))
  have h17 : CO A B E := h7.2.2.1
  have h18 : CO B A E := («lemma:collinearorder» A B E h17).1
  have h19 : CO B A C := («lemma:collinearorder» A B C h16).1
  have h20 : NE B A := «lemma:inequalitysymmetric» A B h5
  have h28 : NE C Q := by
    intro h21
    have h22 : RR E C M := by subst h21; exact h9
    have h23 : CO A E C := «lemma:collinear4» B A E C h18 h19 h20
    have h24 : CO E C A := («lemma:collinearorder» A E C h23).2.1
    have h25 : NE A C := («lemma:betweennotequal» A C B h1).2.1
    have h26 : RR A C M := «lemma:collinearright» E C M A h22 h24 h25
    have h27 : ¬(RR A C M) := h3.2.2
    exact h27 h26
  have h29 : CO A B E := h7.2.2.1
  have h30 : CO A B C := h16
  have h31 : CO A B Q := h7.2.1
  have h32 : CO C Q E := «lemma:collinear5» A B C Q E h5 h30 h31 h29
  have h33 : CO E Q C := («lemma:collinearorder» C Q E h32).2.2.2.2
  have h34 : RR C Q M := «lemma:collinearright» E Q M C h9 h33 h28
  have h35 : NE Q C := «lemma:inequalitysymmetric» C Q h28
  obtain ⟨G, h36⟩ := «proposition:10» Q C h35
  have h37 : BE Q G C := h36.1
  have h38 : EE G Q G C := h36.2
  have h55 : NE M G := by
    intro h39
    have h40 : BE Q M C := by subst h39; exact h37
    have h41 : CO Q M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h40))))
    have h42 : CO A B Q := h7.2.1
    have h43 : CO A B C := h16
    have h44 : CO B Q C := «lemma:collinear4» A B Q C h42 h43 h5
    have h45 : CO Q C M := («lemma:collinearorder» Q M C h41).2.2.2.1
    have h46 : CO Q C B := («lemma:collinearorder» B Q C h44).2.1
    have h47 : NE Q C := («lemma:betweennotequal» Q M C h40).2.2
    have h48 : CO C M B := «lemma:collinear4» Q C M B h45 h46 h47
    have h49 : CO C B M := («lemma:collinearorder» C M B h48).2.2.2.1
    have h50 : CO C B A := («lemma:collinearorder» B A C h19).2.2.1
    have h51 : NE C B := («lemma:betweennotequal» A C B h1).1
    have h52 : CO B M A := «lemma:collinear4» C B M A h49 h50 h51
    have h53 : CO A B M := («lemma:collinearorder» B M A h52).2.2.1
    have h54 : NC A B M := h3.1
    exact nc_co_false h54 h53
  obtain ⟨H, h56⟩ := «lemma:extension» M G M G h55 h55
  have h57 : BE M G H := h56.1
  have h58 : EE G H M G := h56.2
  have h59 : EE M G G H := «lemma:congruencesymmetric» G H M G h58
  have h60 : MI M G H := ⟨h57, h59⟩
  have h61 : EE Q G G C := («lemma:congruenceflip» G Q G C h38).2.1
  have h62 : MI Q G C := ⟨h37, h61⟩
  have h63 : CO Q G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h37))))
  have h64 : CO C Q G := («lemma:collinearorder» Q G C h63).2.2.1
  have h65 : NE Q G := («lemma:betweennotequal» Q G C h37).2.1
  have h66 : NE G Q := «lemma:inequalitysymmetric» Q G h65
  have h67 : RR G Q M := «lemma:collinearright» C Q M G h34 h64 h66
  have h68 : MI Q G C := h62
  have h69 : MI M G H := h60
  obtain ⟨J, h70⟩ := «lemma:extension» M Q M Q h14 h14
  have h71 : BE M Q J := h70.1
  have h72 : EE Q J M Q := h70.2
  have h73 : EE M Q Q J := «lemma:congruencesymmetric» Q J M Q h72
  have h74 : RR M Q G := «lemma:8.2» G Q M h67
  have h75 : EE M G J G := «lemma:rightreverse» M Q G J h74 h71 h73
  have h76 : BE J Q M := «axiom:betweennesssymmetry» M Q J h71
  have h77 : EE J Q M Q := («lemma:congruenceflip» Q J M Q h72).2.1
  have h78 : EE J G M G := «lemma:congruencesymmetric» M G J G h75
  have h79 : RR J Q G := ⟨M, h76, h77, h78, h65⟩
  have h83 : NE J G := by
    intro h80
    have h81 : CO J Q G := Or.inr (Or.inl h80)
    have h82 : NC J Q G := «lemma:rightangleNC» J Q G h79
    exact nc_co_false h82 h81
  obtain ⟨K, h84⟩ := «lemma:extension» J G J G h83 h83
  have h85 : BE J G K := h84.1
  have h86 : EE G K J G := h84.2
  have h87 : EE J G G K := «lemma:congruencesymmetric» G K J G h86
  have h88 : MI J G K := ⟨h85, h87⟩
  have h89 : EE M Q H C := «lemma:pointreflectionisometry» M G H Q C h69 h68 h14
  have h90 : NE J Q := («lemma:betweennotequal» J Q M h76).2.1
  have h91 : NE Q J := «lemma:inequalitysymmetric» J Q h90
  have h92 : NE M J := («lemma:betweennotequal» M Q J h71).2.2
  have h93 : EE Q J C K := «lemma:pointreflectionisometry» Q G C J K h68 h88 h91
  have h94 : EE M J H K := «lemma:pointreflectionisometry» M G H J K h69 h88 h92
  have h95 : BE H C K := «lemma:betweennesspreserved» M Q H C J K h89 h94 h93 h71
  have h96 : EE H G G M := («lemma:congruenceflip» G H M G h58).1
  have h97 : EE M G J G := h75
  have h98 : EE G M J G := («lemma:congruenceflip» M G J G h97).2.1
  have h99 : EE H G J G := «lemma:congruencetransitive» H G G M J G h96 h98
  have h100 : EE J G G K := «lemma:congruencesymmetric» G K J G h86
  have h101 : EE H G G K := «lemma:congruencetransitive» H G J G G K h99 h100
  have h102 : EE H G K G := («lemma:congruenceflip» H G G K h101).2.2
  have h103 : NE G C := («lemma:betweennotequal» Q G C h37).1
  have h104 : BE H C K := h95
  have h105 : EE H C M Q := «lemma:congruencesymmetric» M Q H C h89
  have h106 : EE M Q Q J := «lemma:congruencesymmetric» Q J M Q h72
  have h107 : EE H C Q J := «lemma:congruencetransitive» H C M Q Q J h105 h106
  have h108 : EE Q J C K := h93
  have h109 : EE H C C K := «lemma:congruencetransitive» H C Q J C K h107 h108
  have h110 : EE H C K C := («lemma:congruenceflip» H C C K h109).2.2
  have h111 : EE H G K G := h102
  have h112 : NE G C := («lemma:betweennotequal» Q G C h37).1
  have h113 : NE C G := «lemma:inequalitysymmetric» G C h112
  have h114 : RR H C G := ⟨K, h104, h110, h111, h113⟩
  have h115 : RR G C H := «lemma:8.2» H C G h114
  have h116 : CO A B Q := h7.2.1
  have h117 : CO A B C := h16
  have h118 : A = A := «cn:equalityreflexive» A
  have h119 : CO A B A := Or.inr (Or.inl h118)
  have h120 : CO Q C A := «lemma:collinear5» A B Q C A h5 h116 h117 h119
  have h121 : CO Q C G := («lemma:collinearorder» C Q G h64).1
  have h122 : CO C A G := «lemma:collinear4» Q C A G h120 h121 h35
  have h123 : RR G C H := h115
  have h124 : CO G C A := («lemma:collinearorder» C A G h122).2.2.1
  have h125 : NE A C := («lemma:betweennotequal» A C B h1).2.1
  have h126 : RR A C H := «lemma:collinearright» G C H A h123 h124 h125
  have h127 : CO C A B := («lemma:collinearorder» A B C h117).2.2.1
  have h128 : NE C A := «lemma:inequalitysymmetric» A C h125
  have h129 : CO A G B := «lemma:collinear4» C A G B h122 h127 h128
  have h130 : CO A B G := («lemma:collinearorder» A G B h129).2.2.2.1
  have h131 : SS M P A B := h3.2.1
  have h132 : SS P M A B := («lemma:samesidesymmetric» M P A B h131).1
  have h133 : OS M A B H := ⟨G, h57, h130, h4⟩
  have h134 : OS P A B H := «lemma:planeseparation» P M A B H h132 h133
  have h135 : OS H A B P := «lemma:oppositesidesymmetric» P A B H h134
  have h136 : (RR A C H) ∧ (OS H A B P) := ⟨h126, h135⟩
  exact ⟨H, h136⟩

end Euclid
