import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition2
import EuclidLean.L_anglesumNC
import EuclidLean.L_anglesumrespectscongruence
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_crossbar4
import EuclidLean.L_doublesum
import EuclidLean.L_doublesum2
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extensionunique
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_localextension
import EuclidLean.L_ray4
import EuclidLean.L_sumofequalsisdouble
import EuclidLean.Prop05
import EuclidLean.Prop32
import EuclidLean.PropIII_20A
import EuclidLean.PropIII_20C

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.20» (E D C B K M U V : 𝕄) (h1 : EE E D E C) (h2 : EE E D E B) (h3 : NC D B C) (h4 : NC E D B) (h5 : NC E D C) (h6 : EE E K E M) (h7 : BE K E M) (h8 : BE D U B) (h9 : BE D V C) (h10 : CO K M U) (h11 : CO K M V) :
    DA B E C B D C := by
  have h12 : EE E C E D := «lemma:congruencesymmetric» E D E C h1
  have h13 : EE E C E B := «lemma:congruencetransitive» E C E D E B h12 h2
  have h14 : EE E B E C := «lemma:congruencesymmetric» E C E B h13
  have h15 : EE E B E D := «lemma:congruencetransitive» E B E C E D h14 h12
  have h16 : NE D E := («lemma:NCdistinct» E D C h5).2.2.2.1
  have h17 : NE E D := («lemma:NCdistinct» E D C h5).1
  obtain ⟨G, h18⟩ := «lemma:localextension» D E D h16 h17
  have h19 : BE D E G := h18.1
  have h20 : EE E G E D := h18.2
  have h21 : CO D B U := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h8)))))
  have h22 : CO D C V := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h9)))))
  have h23 : D = D := «cn:equalityreflexive» D
  have h24 : CO D B D := Or.inr (Or.inl h23)
  have h25 : CO B D U := («lemma:collinearorder» D B U h21).1
  have h26 : NE D U := («lemma:betweennotequal» D U B h8).2.1
  have h27 : NE U D := «lemma:inequalitysymmetric» D U h26
  have h28 : NC U D C := «lemma:NChelper» D B C U D h3 h21 h24 h27
  have h29 : NC C D U := («lemma:NCorder» U D C h28).2.2.2.2
  have h30 : C = C := «cn:equalityreflexive» C
  have h31 : CO C D V := («lemma:collinearorder» D C V h22).1
  have h32 : D = D := «cn:equalityreflexive» D
  have h33 : CO C D D := Or.inr (Or.inr (Or.inl h32))
  have h34 : CO C D V := («lemma:collinearorder» D C V h22).1
  have h35 : NE D V := («lemma:betweennotequal» D V C h9).2.1
  have h36 : NC D V U := «lemma:NChelper» C D U D V h29 h33 h34 h35
  have h37 : NC D U V := («lemma:NCorder» D V U h36).2.2.2.1
  have h38 : NE U V := («lemma:NCdistinct» D U V h37).2.1
  have h39 : CO K E M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
  have h40 : CO K M E := («lemma:collinearorder» K E M h39).2.2.2.1
  have h41 : CO K M U := h10
  have h42 : NE K M := («lemma:betweennotequal» K E M h7).2.2
  have h43 : CO M E U := «lemma:collinear4» K M E U h40 h41 h42
  have h44 : CO K M V := h11
  have h45 : CO M E V := «lemma:collinear4» K M E V h40 h44 h42
  have h46 : NE E M := («lemma:betweennotequal» K E M h7).1
  have h47 : NE M E := «lemma:inequalitysymmetric» E M h46
  have h48 : CO E U V := «lemma:collinear4» M E U V h43 h45 h47
  have h49 : CO U V E := («lemma:collinearorder» E U V h48).2.1
  have h50 : (U = V) ∨ (U = E) ∨ (V = E) ∨ (BE V U E) ∨ (BE U V E) ∨ (BE U E V) := h49
  have h189 : DA B E C B D C := by
    rcases h50 with h52 | h57 | h96 | h135 | h138 | h153
    · have h55 : DA B E C B D C := by
        have hf : (¬(DA B E C B D C)) → False := by
          intro h53
          have h54 : NE U V := («lemma:NCdistinct» D U V h37).2.1
          exact h54 h52
        exact Classical.byContradiction hf
      exact h55
    · have h58 : NC C D E := («lemma:NCorder» E D C h5).2.2.2.2
      have h59 : TR C D E := h58
      have h60 : BE D E G := h18.1
      have h61 : AS E C D C D E C E G := «proposition:32» C D E G h59 h60
      have h62 : EE E D E C := h1
      have h63 : TR E D C := h5
      have h64 : IS E D C := ⟨h63, h62⟩
      have h65 : EA E D C E C D := «proposition:05» E D C h64
      have h66 : EA C D E D C E := «lemma:equalanglesflip» E D C E C D h65
      have h67 : EA C D E E D C := «lemma:ABCequalsCBA» C D E h58
      have h68 : EA E D C E D C := «lemma:equalanglesreflexive» E D C h5
      have h69 : EA E C D E D C := «lemma:equalanglessymmetric» E D C E C D h65
      have h70 : AS E D C E D C C E G := «lemma:anglesumrespectscongruence» E C D C D E C E G E D C E D C h61 h69 h67
      have h71 : BE D U G := by subst h57; exact h19
      have h72 : EE E G E D := h18.2
      have h73 : EE E D E B := h2
      have h74 : EE E G E B := «lemma:congruencetransitive» E G E D E B h72 h73
      have h75 : BE D E G := h18.1
      have h76 : BE D E B := by subst h57; exact h8
      have h77 : G = B := «lemma:extensionunique» D E G B h75 h76 h74
      have h78 : B = G := «lemma:equalitysymmetric» G B h77
      have h79 : AS E D C E D C C E B := by subst h77; exact h70
      have h80 : NC C E B := «lemma:anglesumNC» E D C E D C C E B h79
      have h81 : EA C E B B E C := «lemma:ABCequalsCBA» C E B h80
      have h82 : AS E D C E D C B E C := «lemma:angleaddition2» E D C E D C C E B B E C h79 h81
      have h83 : C = C := «cn:equalityreflexive» C
      have h84 : NE D E := («lemma:betweennotequal» D E B h76).2.1
      have h85 : RA D E B := «lemma:ray4» D B E (Or.inr (Or.inr (h76))) h84
      have h86 : NE D C := («lemma:NCdistinct» U D C h28).2.1
      have h87 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl h83)) h86
      have h88 : NC E D C := h5
      have h89 : EA E D C E D C := «lemma:equalanglesreflexive» E D C h88
      have h90 : EA E D C B D C := «lemma:equalangleshelper» E D C E D C B C h89 h85 h87
      have h91 : AS B D C B D C B E C := «lemma:anglesumrespectscongruence» E D C E D C B E C B D C B D C h82 h90 h90
      have h92 : NC B D C := («lemma:NCorder» D B C h3).1
      have h93 : EA B D C B D C := «lemma:equalanglesreflexive» B D C h92
      have h94 : DA B E C B D C := «lemma:sumofequalsisdouble» B D C B D C B E C h93 h91
      exact h94
    · have h97 : NC B D E := («lemma:NCorder» E D B h4).2.2.2.2
      have h98 : TR B D E := h97
      have h99 : BE D E G := h18.1
      have h100 : AS E B D B D E B E G := «proposition:32» B D E G h98 h99
      have h101 : EE E D E B := h2
      have h102 : TR E D B := h4
      have h103 : IS E D B := ⟨h102, h101⟩
      have h104 : EA E D B E B D := «proposition:05» E D B h103
      have h105 : EA B D E D B E := «lemma:equalanglesflip» E D B E B D h104
      have h106 : EA B D E E D B := «lemma:ABCequalsCBA» B D E h97
      have h107 : EA E D B E D B := «lemma:equalanglesreflexive» E D B h4
      have h108 : EA E B D E D B := «lemma:equalanglessymmetric» E D B E B D h104
      have h109 : AS E D B E D B B E G := «lemma:anglesumrespectscongruence» E B D B D E B E G E D B E D B h100 h108 h106
      have h110 : BE D V G := by subst h96; exact h19
      have h111 : EE E G E D := h18.2
      have h112 : EE E D E C := h1
      have h113 : EE E G E C := «lemma:congruencetransitive» E G E D E C h111 h112
      have h114 : BE D E G := h18.1
      have h115 : BE D E C := by subst h96; exact h9
      have h116 : G = C := «lemma:extensionunique» D E G C h114 h115 h113
      have h117 : C = G := «lemma:equalitysymmetric» G C h116
      have h118 : AS E D B E D B B E C := by subst h116; exact h109
      have h119 : B = B := «cn:equalityreflexive» B
      have h120 : NE D E := («lemma:betweennotequal» D E C h115).2.1
      have h121 : RA D E C := «lemma:ray4» D C E (Or.inr (Or.inr (h115))) h120
      have h122 : NE D B := («lemma:NCdistinct» D B C h3).1
      have h123 : RA D B B := «lemma:ray4» D B B (Or.inr (Or.inl h119)) h122
      have h124 : NC E D B := h4
      have h125 : EA E D B E D B := «lemma:equalanglesreflexive» E D B h124
      have h126 : EA E D B C D B := «lemma:equalangleshelper» E D B E D B C B h125 h121 h123
      have h127 : NC C D B := («lemma:NCorder» D B C h3).2.2.1
      have h128 : EA C D B B D C := «lemma:ABCequalsCBA» C D B h127
      have h129 : EA E D B B D C := «lemma:equalanglestransitive» E D B C D B B D C h126 h128
      have h130 : AS B D C B D C B E C := «lemma:anglesumrespectscongruence» E D B E D B B E C B D C B D C h118 h129 h129
      have h131 : NC B D C := («lemma:NCorder» D B C h3).1
      have h132 : EA B D C B D C := «lemma:equalanglesreflexive» B D C h131
      have h133 : DA B E C B D C := «lemma:sumofequalsisdouble» B D C B D C B E C h132 h130
      exact h133
    · have h136 : DA B E C B D C := «proposition:III.20C» E D C B K M U V h1 h2 h3 h4 h5 h6 h7 h8 h9 h41 h44 h135
      exact h136
    · have h140 : NC D C B := («lemma:NCorder» D B C h3).2.2.2.1
      have h141 : DA C E B C D B := «proposition:III.20C» E D B C K M V U h2 h1 h140 h5 h4 h6 h7 h9 h8 h44 h41 h138
      have h142 : AS C D B C D B C E B := «lemma:doublesum2» C E B C D B h141
      have h143 : NC C E B := «lemma:anglesumNC» C D B C D B C E B h142
      have h144 : EA C E B B E C := «lemma:ABCequalsCBA» C E B h143
      have h145 : NC C D B := («lemma:NCorder» D C B h140).1
      have h146 : EA C D B B D C := «lemma:ABCequalsCBA» C D B h145
      have h147 : EA B E C C E B := «lemma:equalanglesflip» C E B B E C h144
      have h148 : EA C E B B E C := «lemma:equalanglessymmetric» B E C C E B h147
      have h149 : AS B D C B D C C E B := «lemma:anglesumrespectscongruence» C D B C D B C E B B D C B D C h142 h146 h146
      have h150 : AS B D C B D C B E C := «lemma:angleaddition2» B D C B D C C E B B E C h149 h148
      have h151 : DA B E C B D C := «lemma:doublesum» B D C B E C h150
      exact h151
    · have h155 : NC B D C := («lemma:NCorder» D B C h3).1
      have h156 : CO D U B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
      have h157 : CO B D U := («lemma:collinearorder» D B U h21).1
      have h158 : D = D := «cn:equalityreflexive» D
      have h159 : CO B D D := Or.inr (Or.inr (Or.inl h158))
      have h160 : NE D U := («lemma:betweennotequal» D U B h8).2.1
      have h161 : NC U D C := «lemma:NChelper» B D C U D h155 h157 h159 h27
      have h162 : NC D C U := («lemma:NCorder» C D U h29).1
      have h163 : CO D C D := Or.inr (Or.inl h158)
      have h164 : CO D V C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
      have h165 : CO D C V := («lemma:collinearorder» C D V h34).1
      have h166 : NC D V U := «lemma:NChelper» D C U D V h162 h163 h165 h35
      have h167 : NC U D V := («lemma:NCorder» D U V h37).1
      have h168 : TR U D V := h167
      have h169 : NC B D C := («lemma:NCorder» D B C h3).1
      have h170 : BE B U D := «axiom:betweennesssymmetry» D U B h8
      have h171 : BE C V D := «axiom:betweennesssymmetry» D V C h9
      have h172 : BE U E V := h153
      obtain ⟨H, h173⟩ := «lemma:crossbar4» B D C U V E h169 h170 h171 h172
      have h174 : BE D E H := h173.2
      have h175 : BE B H C := h173.1
      have h176 : NC C D B := («lemma:NCorder» D B C h3).2.2.1
      have h177 : NE D E := h16
      have h178 : EE E D E C := h1
      have h179 : EE E D E B := h2
      have h180 : NE C B := («lemma:NCdistinct» C D B h176).2.2.1
      have h181 : NE D B := («lemma:NCdistinct» D B C h3).1
      have h182 : NC D B C := h3
      have h183 : NC E D B := h4
      have h184 : NC E D C := h5
      have h185 : BE B H C := h173.1
      have h186 : BE D E H := h173.2
      have h187 : DA B E C B D C := «proposition:III.20A» D E C B H h177 h178 h179 h180 h181 h182 h183 h184 h186 h185
      exact h187
  exact h189

end Euclid
