import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_NCdistinct
import EuclidLean.L_betweennesspreserved
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_doublereverse
import EuclidLean.L_extension
import EuclidLean.L_extensionunique
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_pointreflectionisometry
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.L_rightreverse
import EuclidLean.Prop10

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:linereflectionisometry» (B A C D E F : 𝕄) (h1 : RR B A C) (h2 : RR A B D) (h3 : BE C A E) (h4 : BE D B F) (h5 : EE A C A E) (h6 : EE B D B F) :
    EE C D E F := by
  obtain ⟨H, h7⟩ := id h1
  obtain ⟨G, h8⟩ := id h2
  have h9 : BE A B G := h8.1
  have h10 : NE A B := («lemma:betweennotequal» A B G h9).2.1
  obtain ⟨M, h11⟩ := «proposition:10» A B h10
  have h12 : BE A M B := h11.1
  have h13 : EE M A M B := h11.2
  have h14 : RR D B A := «lemma:8.2» A B D h2
  have h15 : NE B A := «lemma:inequalitysymmetric» A B h10
  have h16 : BE B M A := «axiom:betweennesssymmetry» A M B h12
  have h17 : RA B A M := «lemma:ray4» B M A (Or.inl h16) h15
  have h18 : RR D B M := «lemma:8.3» D B A M h14 h17
  have h19 : NC D B M := «lemma:rightangleNC» D B M h18
  have h22 : NE D M := by
    intro h20
    have h21 : CO D B M := Or.inr (Or.inl h20)
    exact nc_co_false h19 h21
  have h23 : NE M D := «lemma:inequalitysymmetric» D M h22
  obtain ⟨R, h24⟩ := «lemma:extension» D M M D h22 h23
  have h25 : BE D M R := h24.1
  have h26 : EE M R M D := h24.2
  have h27 : BE D B F := h4
  have h28 : EE D B B F := («lemma:congruenceflip» B D B F h6).2.1
  have h29 : CO D B F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h27))))
  have h30 : NE B F := («lemma:betweennotequal» D B F h27).1
  have h31 : NE F B := «lemma:inequalitysymmetric» B F h30
  have h32 : RR D B A := «lemma:8.2» A B D h2
  have h33 : RR F B A := «lemma:collinearright» D B A F h32 h29 h31
  have h34 : RR F B M := «lemma:8.3» F B A M h33 h17
  have h35 : NC F B M := «lemma:rightangleNC» F B M h34
  have h38 : NE F M := by
    intro h36
    have h37 : CO F B M := Or.inr (Or.inl h36)
    exact nc_co_false h35 h37
  have h39 : NE M F := «lemma:inequalitysymmetric» F M h38
  obtain ⟨Q, h40⟩ := «lemma:extension» F M M F h38 h39
  have h41 : BE F M Q := h40.1
  have h42 : EE M Q M F := h40.2
  have h43 : EE M D M R := «lemma:congruencesymmetric» M R M D h26
  have h44 : EE D M M R := («lemma:congruenceflip» M D M R h43).2.1
  have h45 : MI D M R := ⟨h25, h44⟩
  have h46 : EE M F M Q := «lemma:congruencesymmetric» M Q M F h42
  have h47 : EE F M M Q := («lemma:congruenceflip» M F M Q h46).2.1
  have h48 : MI F M Q := ⟨h41, h47⟩
  have h49 : EE M B M A := «lemma:congruencesymmetric» M A M B h13
  have h50 : EE B M M A := («lemma:congruenceflip» M B M A h49).2.1
  have h51 : BE B M A := «axiom:betweennesssymmetry» A M B h12
  have h52 : MI B M A := ⟨h51, h50⟩
  have h53 : EE F B Q A := «lemma:pointreflectionisometry» F M Q B A h48 h52 h31
  have h54 : EE B D B F := h6
  have h55 : EE B F F B := «cn:equalityreverse» B F
  have h56 : EE B D F B := «lemma:congruencetransitive» B D B F F B h54 h55
  have h57 : RR B A C := h1
  have h58 : RR C A B := «lemma:8.2» B A C h57
  have h59 : RA A B M := «lemma:ray4» A M B (Or.inl h12) h10
  have h60 : RR C A M := «lemma:8.3» C A B M h58 h59
  have h61 : BE Q M F := «axiom:betweennesssymmetry» F M Q h41
  have h62 : BE R M D := «axiom:betweennesssymmetry» D M R h25
  have h63 : RR D B M := h18
  have h64 : BE D B F := h4
  have h65 : EE D B B F := («lemma:congruenceflip» B D F B h56).1
  have h66 : EE D M F M := «lemma:rightreverse» D B M F h63 h64 h65
  have h67 : EE F M D M := «lemma:congruencesymmetric» D M F M h66
  have h68 : EE F M M Q := («lemma:congruenceflip» M F M Q h46).2.1
  have h69 : EE D M M R := h44
  have h70 : EE Q M F M := («lemma:congruenceflip» M Q M F h42).1
  have h71 : EE Q M D M := «lemma:congruencetransitive» Q M F M D M h70 h67
  have h72 : EE Q M M R := «lemma:congruencetransitive» Q M D M M R h71 h69
  have h73 : EE Q M R M := («lemma:congruenceflip» Q M M R h72).2.2
  have h74 : EE M F M D := («lemma:congruenceflip» F M D M h67).1
  have h75 : RR C A M := h60
  have h76 : BE C A E := h3
  have h77 : EE C A A E := («lemma:congruenceflip» A C A E h5).2.1
  have h78 : EE C M E M := «lemma:rightreverse» C A M E h75 h76 h77
  have h79 : EE E M C M := «lemma:congruencesymmetric» C M E M h78
  have h80 : EE M E M C := («lemma:congruenceflip» E M C M h79).1
  have h81 : MI D M R := ⟨h25, h69⟩
  have h82 : MI F M Q := ⟨h41, h68⟩
  have h83 : EE M B M A := «lemma:congruencesymmetric» M A M B h13
  have h84 : EE B M M A := («lemma:congruenceflip» M B M A h83).2.1
  have h85 : MI B M A := ⟨h51, h84⟩
  have h86 : EE F B Q A := «lemma:pointreflectionisometry» F M Q B A h82 h85 h31
  have h87 : RR D B A := h14
  have h88 : NC D B A := «lemma:rightangleNC» D B A h87
  have h89 : NE D B := («lemma:NCdistinct» D B A h88).1
  have h90 : EE D B R A := «lemma:pointreflectionisometry» D M R B A h81 h85 h89
  have h91 : EE D B B F := h28
  have h92 : EE Q A F B := «lemma:congruencesymmetric» F B Q A h86
  have h93 : EE B F D B := «lemma:congruencesymmetric» D B B F h91
  have h94 : EE F B D B := («lemma:congruenceflip» B F D B h93).2.1
  have h95 : EE Q A D B := «lemma:congruencetransitive» Q A F B D B h92 h94
  have h96 : EE Q A R A := «lemma:congruencetransitive» Q A D B R A h95 h90
  have h97 : EE Q A A R := («lemma:congruenceflip» Q A R A h96).2.2
  have h98 : MI D M R := h45
  have h99 : MI F M Q := h48
  have h100 : NE D F := («lemma:betweennotequal» D B F h64).2.2
  have h101 : EE D F R Q := «lemma:pointreflectionisometry» D M R F Q h98 h99 h100
  have h102 : EE F D Q R := («lemma:congruenceflip» D F R Q h101).1
  have h103 : BE F B D := «axiom:betweennesssymmetry» D B F h64
  have h104 : EE F B Q A := h53
  have h105 : EE B D A R := («lemma:congruenceflip» D B R A h90).1
  have h106 : BE Q A R := «lemma:betweennesspreserved» F B Q A D R h104 h102 h105 h103
  have h107 : MI Q A R := ⟨h106, h97⟩
  have h108 : EE E A A C := («lemma:doublereverse» C A A E h77).1
  have h109 : BE E A C := «axiom:betweennesssymmetry» C A E h76
  have h110 : MI E A C := ⟨h109, h108⟩
  have h165 : EE C D E F := by
    have hor : (NE E Q) ∨ (E = Q) := Classical.byCases (fun h : NE E Q => Or.inl h) (fun h => Or.inr (Classical.byContradiction h))
    rcases hor with h112 | h121
    · have h113 : EE E Q C R := «lemma:pointreflectionisometry» E A C Q R h110 h107 h112
      have h114 : EE Q E R C := («lemma:congruenceflip» E Q C R h113).1
      have h115 : EE M E M C := h80
      have h116 : EE Q M R M := h73
      have h117 : EE M F M D := h74
      have h118 : EE E F C D := «axiom:5-line» M F M D Q E R C h117 h114 h115 h61 h62 h116
      have h119 : EE C D E F := «lemma:congruencesymmetric» E F C D h118
      exact h119
    · have h122 : MI F M E := by subst h121; exact h48
      have h123 : MI B M A := h52
      have h124 : MI D M R := h45
      have h125 : BE F B D := h103
      have h126 : NE F B := («lemma:betweennotequal» F B D h125).2.1
      have h127 : NE F D := («lemma:betweennotequal» F B D h125).2.2
      have h128 : NE B D := («lemma:betweennotequal» F B D h125).1
      have h129 : EE F B E A := «lemma:pointreflectionisometry» F M E B A h122 h123 h126
      have h130 : EE B D A R := «lemma:pointreflectionisometry» B M A D R h123 h124 h128
      have h131 : EE F D E R := «lemma:pointreflectionisometry» F M E D R h122 h124 h127
      have h132 : BE E A R := «lemma:betweennesspreserved» F B E A D R h129 h131 h130 h125
      have h133 : BE E A C := «axiom:betweennesssymmetry» C A E h76
      have h134 : EE A C A C := «cn:congruencereflexive» A C
      have h135 : EE A R B D := «lemma:congruencesymmetric» B D A R h130
      have h136 : EE B D B F := h6
      have h137 : EE A R B F := «lemma:congruencetransitive» A R B D B F h135 h136
      have h138 : EE B F A E := («lemma:congruenceflip» F B E A h129).1
      have h139 : EE A R A E := «lemma:congruencetransitive» A R B F A E h137 h138
      have h140 : EE A E A C := «lemma:congruencesymmetric» A C A E h5
      have h141 : EE A R A C := «lemma:congruencetransitive» A R A E A C h139 h140
      have h142 : R = C := «lemma:extensionunique» E A R C h132 h133 h141
      have h143 : CO D B F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h64))))
      have h144 : NE B F := («lemma:betweennotequal» D B F h64).1
      have h145 : NE F B := «lemma:inequalitysymmetric» B F h144
      have h146 : RR D B M := h18
      have h147 : RR F B M := «lemma:collinearright» D B M F h146 h143 h145
      have h148 : EE F B B D := («lemma:congruenceflip» B F D B h93).1
      have h149 : EE F M D M := «lemma:rightreverse» F B M D h147 h125 h148
      have h150 : EE F M M D := («lemma:congruenceflip» M F M D h74).2.1
      have h151 : EE M D M R := h43
      have h152 : EE F M M R := «lemma:congruencetransitive» F M M D M R h150 h151
      have h153 : EE F M M C := by subst h142; exact h152
      have h154 : EE D M F M := «lemma:congruencesymmetric» F M D M h149
      have h155 : EE F M M E := by subst h121; exact h47
      have h156 : EE D M M E := «lemma:congruencetransitive» D M F M M E h154 h155
      have h157 : EE M C F M := «lemma:congruencesymmetric» F M M C h153
      have h158 : EE C M F M := («lemma:congruenceflip» M C F M h157).2.1
      have h159 : EE M D M E := («lemma:congruenceflip» D M M E h156).2.1
      have h160 : BE C M D := by subst h142; exact h62
      have h161 : BE F M E := by subst h121; exact h41
      have h162 : EE C D F E := «cn:sumofparts» C M F M D E h158 h159 h160 h161
      have h163 : EE C D E F := («lemma:congruenceflip» C D F E h162).2.2
      exact h163
  exact h165

end Euclid
