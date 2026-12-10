import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennesspreserved
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_parallelflip
import EuclidLean.L_pointreflectionisometry
import EuclidLean.L_ray4
import EuclidLean.Prop10
import EuclidLean.Prop27

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:31» (B D C A : 𝕄) (h1 : BE B D C) (h2 : NC B C A) :
    ∃ X Y Z, (BE X A Y) ∧ (EA Y A D A D B) ∧ (EA Y A D B D A) ∧ (EA D A Y B D A) ∧ (EA X A D A D C) ∧ (EA X A D C D A) ∧ (EA D A X C D A) ∧ (PR X Y B C) ∧ (EE X A D C) ∧ (EE A Y B D) ∧ (EE A Z Z D) ∧ (EE X Z Z C) ∧ (EE B Z Z Y) ∧ (BE X Z C) ∧ (BE B Z Y) ∧ (BE A Z D) := by
  have h3 : CO B D C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  have h7 : NE A D := by
    intro h4
    have h5 : CO B A C := by subst h4; exact h3
    have h6 : CO B C A := («lemma:collinearorder» B A C h5).2.2.2.1
    exact nc_co_false h2 h6
  obtain ⟨M, h8⟩ := «proposition:10» A D h7
  have h9 : BE A M D := h8.1
  have h10 : EE M A M D := h8.2
  have h11 : EE A M M D := («lemma:congruenceflip» M A M D h10).2.1
  have h12 : CO C B D := («lemma:collinearorder» B D C h3).2.2.1
  have h13 : B = B := «cn:equalityreflexive» B
  have h14 : CO C B B := Or.inr (Or.inr (Or.inl h13))
  have h15 : NC C B A := («lemma:NCorder» B C A h2).1
  have h16 : NE B D := («lemma:betweennotequal» B D C h1).2.1
  have h17 : NC B D A := «lemma:NChelper» C B A B D h15 h14 h12 h16
  have h18 : CO B D C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  have h19 : D = D := «cn:equalityreflexive» D
  have h20 : CO B D D := Or.inr (Or.inr (Or.inl h19))
  have h21 : NE D C := («lemma:betweennotequal» B D C h1).1
  have h22 : NE C D := «lemma:inequalitysymmetric» D C h21
  have h23 : NC C D A := «lemma:NChelper» B D A C D h17 h18 h20 h22
  have h24 : NC A D C := («lemma:NCorder» C D A h23).2.2.2.2
  have h25 : CO A M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
  have h26 : CO A D M := («lemma:collinearorder» A M D h25).2.2.2.1
  have h27 : A = A := «cn:equalityreflexive» A
  have h28 : CO A D A := Or.inr (Or.inl h27)
  have h29 : NE A M := («lemma:betweennotequal» A M D h9).2.1
  have h30 : NC A M C := «lemma:NChelper» A D C A M h24 h28 h26 h29
  have h34 : NE C M := by
    intro h31
    have h32 : CO A C M := Or.inr (Or.inr (Or.inl h31))
    have h33 : CO A M C := («lemma:collinearorder» A C M h32).2.2.2.1
    exact nc_co_false h30 h33
  have h35 : NE M C := «lemma:inequalitysymmetric» C M h34
  obtain ⟨E, h36⟩ := «lemma:extension» C M M C h34 h35
  have h37 : BE C M E := h36.1
  have h38 : EE M E M C := h36.2
  have h39 : EE M C M E := «lemma:congruencesymmetric» M E M C h38
  have h40 : EE C M M E := («lemma:congruenceflip» M C M E h39).2.1
  have h41 : MI C M E := ⟨h37, h40⟩
  have h42 : NE A M := («lemma:betweennotequal» A M D h9).2.1
  have h43 : NC A D B := («lemma:NCorder» B D A h17).2.2.2.2
  have h44 : NC A M B := «lemma:NChelper» A D B A M h43 h28 h26 h42
  have h48 : NE B M := by
    intro h45
    have h46 : CO A B M := Or.inr (Or.inr (Or.inl h45))
    have h47 : CO A M B := («lemma:collinearorder» A B M h46).2.2.2.1
    exact nc_co_false h44 h47
  have h49 : NE M B := «lemma:inequalitysymmetric» B M h48
  obtain ⟨F, h50⟩ := «lemma:extension» B M M B h48 h49
  have h51 : BE B M F := h50.1
  have h52 : EE M F M B := h50.2
  have h53 : EE M F B M := («lemma:congruenceflip» M F M B h52).2.2
  have h54 : EE B M M F := «lemma:congruencesymmetric» M F B M h53
  have h55 : MI B M F := ⟨h51, h54⟩
  have h56 : EE M D M A := «lemma:congruencesymmetric» M A M D h10
  have h57 : BE D M A := «axiom:betweennesssymmetry» A M D h9
  have h58 : EE D M M A := («lemma:congruenceflip» M D M A h56).2.1
  have h59 : MI D M A := ⟨h57, h58⟩
  have h60 : NE B D := («lemma:betweennotequal» B D C h1).2.1
  have h61 : NE D C := («lemma:betweennotequal» B D C h1).1
  have h62 : NE B C := («lemma:NCdistinct» B C A h2).1
  have h63 : EE B D F A := «lemma:pointreflectionisometry» B M F D A h55 h59 h60
  have h64 : EE D C A E := «lemma:pointreflectionisometry» D M A C E h59 h41 h61
  have h65 : EE B C F E := «lemma:pointreflectionisometry» B M F C E h55 h41 h62
  have h66 : BE B D C := h1
  have h67 : BE F A E := «lemma:betweennesspreserved» B D F A C E h63 h65 h64 h66
  have h68 : BE E A F := «axiom:betweennesssymmetry» F A E h67
  have h69 : F = F := «cn:equalityreflexive» F
  have h70 : NE A F := («lemma:betweennotequal» E A F h68).1
  have h71 : RA A F F := «lemma:ray4» A F F (Or.inr (Or.inl h69)) h70
  have h72 : B = B := «cn:equalityreflexive» B
  have h73 : NE B D := («lemma:betweennotequal» B D C h66).2.1
  have h74 : NE D B := «lemma:inequalitysymmetric» B D h73
  have h75 : RA D B B := «lemma:ray4» D B B (Or.inr (Or.inl h72)) h74
  have h76 : A = A := «cn:equalityreflexive» A
  have h77 : NE D A := («lemma:betweennotequal» D M A h57).2.2
  have h78 : RA D A A := «lemma:ray4» D A A (Or.inr (Or.inl h76)) h77
  have h79 : D = D := «cn:equalityreflexive» D
  have h80 : NE A D := «lemma:inequalitysymmetric» D A h77
  have h81 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl h79)) h80
  have h82 : NC B M A := («lemma:NCorder» A M B h44).2.2.2.2
  have h83 : CO B M F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h51))))
  have h84 : M = M := «cn:equalityreflexive» M
  have h85 : CO B M M := Or.inr (Or.inr (Or.inl h84))
  have h86 : NE M F := («lemma:betweennotequal» B M F h51).1
  have h87 : NE F M := «lemma:inequalitysymmetric» M F h86
  have h88 : NC F M A := «lemma:NChelper» B M A F M h82 h83 h85 h87
  have h89 : NC A M F := («lemma:NCorder» F M A h88).2.2.2.2
  have h90 : CO A M A := Or.inr (Or.inl h76)
  have h91 : CO A M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
  have h92 : NC A D F := «lemma:NChelper» A M F A D h89 h90 h91 h80
  have h93 : NC F A D := («lemma:NCorder» A D F h92).2.2.1
  have h94 : EE D B A F := («lemma:congruenceflip» B D F A h63).1
  have h95 : MI B M F := h55
  have h96 : MI A M D := ⟨h9, h11⟩
  have h97 : NE B A := («lemma:NCdistinct» C B A h15).2.1
  have h98 : EE B A F D := «lemma:pointreflectionisometry» B M F A D h95 h96 h97
  have h99 : EE F D B A := «lemma:congruencesymmetric» B A F D h98
  have h100 : RA A F F := h71
  have h101 : RA A D D := h81
  have h102 : RA D B B := h75
  have h103 : RA D A A := h78
  have h104 : EE A F D B := «lemma:congruencesymmetric» D B A F h94
  have h105 : EE A D D A := «cn:equalityreverse» A D
  have h106 : EA F A D B D A := ⟨F, D, B, A, h100, h101, h102, h103, h104, h105, h99, h93⟩
  have h107 : NC B D A := «lemma:NChelper» C B A B D h15 h14 h12 h73
  have h108 : EA B D A A D B := «lemma:ABCequalsCBA» B D A h107
  have h109 : EA F A D A D B := «lemma:equalanglestransitive» F A D B D A A D B h106 h108
  have h110 : EA A D B F A D := «lemma:equalanglessymmetric» F A D A D B h109
  have h111 : NC D A B := («lemma:NCorder» A D B h43).1
  have h112 : NC F A D := («lemma:NCorder» A D F h92).2.2.1
  have h113 : EA F A D D A F := «lemma:ABCequalsCBA» F A D h112
  have h114 : EA A D B D A F := «lemma:equalanglestransitive» A D B F A D D A F h110 h113
  have h115 : EA D A F A D B := «lemma:equalanglessymmetric» A D B D A F h114
  have h116 : NC A D B := («lemma:NCorder» D A B h111).1
  have h117 : EA A D B B D A := «lemma:ABCequalsCBA» A D B h116
  have h118 : EA D A F B D A := «lemma:equalanglestransitive» D A F A D B B D A h115 h117
  have h119 : OS B A D F := ⟨M, h51, h26, h116⟩
  have h120 : OS F A D B := «lemma:oppositesidesymmetric» B A D F h119
  have h121 : BE F A E := h67
  have h122 : BE C D B := «axiom:betweennesssymmetry» B D C h66
  have h123 : PR F E C B := «proposition:27» F A E C D B h121 h122 h109 h120
  have h124 : PR E F B C := («lemma:parallelflip» F E C B h123).2.2
  have h125 : EE D C E A := («lemma:congruenceflip» D C A E h64).2.2
  have h126 : EE E A D C := «lemma:congruencesymmetric» D C E A h125
  have h127 : EE B D A F := («lemma:congruenceflip» D B A F h94).2.1
  have h128 : EE A F B D := «lemma:congruencesymmetric» B D A F h127
  have h129 : EE M C E M := («lemma:congruenceflip» C M M E h40).1
  have h130 : EE E M M C := «lemma:congruencesymmetric» M C E M h129
  have h131 : NE E A := («lemma:betweennotequal» E A F h68).2.1
  have h132 : NE A E := «lemma:inequalitysymmetric» E A h131
  have h133 : E = E := «cn:equalityreflexive» E
  have h134 : RA A E E := «lemma:ray4» A E E (Or.inr (Or.inl h133)) h132
  have h135 : NE D C := («lemma:betweennotequal» B D C h66).1
  have h136 : C = C := «cn:equalityreflexive» C
  have h137 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl h136)) h135
  have h138 : EE E M M C := («lemma:congruenceflip» M E M C h38).2.1
  have h139 : BE E M C := «axiom:betweennesssymmetry» C M E h37
  have h140 : MI E M C := ⟨h139, h138⟩
  have h141 : MI D M A := h59
  have h154 : NE E D := by
    intro h142
    have h143 : BE C M D := by subst h142; exact h37
    have h144 : CO C M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h143))))
    have h145 : CO M D C := («lemma:collinearorder» C M D h144).2.1
    have h146 : CO A M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
    have h147 : CO M D A := («lemma:collinearorder» A M D h146).2.1
    have h148 : NE M D := («lemma:betweennotequal» C M D h143).1
    have h149 : CO D C A := «lemma:collinear4» M D C A h145 h147 h148
    have h150 : CO D C B := («lemma:collinearorder» B D C h18).2.1
    have h151 : NE D C := («lemma:betweennotequal» B D C h66).1
    have h152 : CO C A B := «lemma:collinear4» D C A B h149 h150 h151
    have h153 : CO B C A := («lemma:collinearorder» C A B h152).2.2.1
    exact nc_co_false h2 h153
  have h155 : NE D A := («lemma:betweennotequal» D M A h57).2.2
  have h156 : NE A D := «lemma:inequalitysymmetric» D A h155
  have h157 : EE E D C A := «lemma:pointreflectionisometry» E M C D A h140 h141 h154
  have h158 : EE A E D C := «lemma:pointreflectionisometry» A M D E C h96 h140 h132
  have h159 : CO E A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h68))))
  have h160 : CO F A E := («lemma:collinearorder» E A F h159).2.2.2.2
  have h161 : NC F A D := h93
  have h162 : CO F A A := Or.inr (Or.inr (Or.inl h76))
  have h163 : NC E A D := «lemma:NChelper» F A D E A h161 h160 h162 h131
  have h164 : RA A E E := h134
  have h165 : RA A D D := h81
  have h166 : RA D A A := h78
  have h167 : EE A D D A := h105
  have h168 : EE A E D C := h158
  have h169 : EE E D C A := h157
  have h170 : EA E A D C D A := ⟨E, D, C, A, h164, h165, h137, h166, h168, h167, h169, h163⟩
  have h171 : NC C D A := («lemma:NCorder» A D C h24).2.2.2.2
  have h172 : EA C D A A D C := «lemma:ABCequalsCBA» C D A h171
  have h173 : EA E A D A D C := «lemma:equalanglestransitive» E A D C D A A D C h170 h172
  have h174 : NC D A E := («lemma:NCorder» E A D h163).2.2.2.2
  have h175 : EA D A E E A D := «lemma:ABCequalsCBA» D A E h174
  have h176 : EA D A E C D A := «lemma:equalanglestransitive» D A E E A D C D A h175 h170
  have h177 : (BE E A F) ∧ (EA F A D A D B) ∧ (EA F A D B D A) ∧ (EA D A F B D A) ∧ (EA E A D A D C) ∧ (EA E A D C D A) ∧ (EA D A E C D A) ∧ (PR E F B C) ∧ (EE E A D C) ∧ (EE A F B D) ∧ (EE A M M D) ∧ (EE E M M C) ∧ (EE B M M F) ∧ (BE E M C) ∧ (BE B M F) ∧ (BE A M D) := ⟨h68, h109, h106, h118, h173, h170, h176, h124, h126, h128, h11, h130, h54, h139, h51, h9⟩
  exact ⟨E, F, M, h177⟩

end Euclid
