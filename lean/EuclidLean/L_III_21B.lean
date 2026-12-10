import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_III_02converse
import EuclidLean.L_III_21A
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_circleNC
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_radiiequal
import EuclidLean.L_ray4
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_samesidetransitive
import EuclidLean.L_twosides
import EuclidLean.PropIII_02

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.21B» (J F P Q A B D E : 𝕄) (h1 : CI J F P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON D J) (h5 : ON E J) (h6 : SS A E B D) (h7 : ¬(SS F A B D)) :
    EA B A D B E D := by
  obtain ⟨x, u, v, h8⟩ := id h6
  have h9 : NC B D A := h8.2.2.2.2.1
  have h10 : NC B D E := h8.2.2.2.2.2
  have h11 : NC A B D := («lemma:NCorder» B D A h9).2.2.1
  have h12 : NE A B := («lemma:NCdistinct» A B D h11).1
  have h13 : NE B D := («lemma:NCdistinct» B D E h10).1
  have h14 : NE A D := («lemma:NCdistinct» A B D h11).2.2.1
  have h15 : NE D B := «lemma:inequalitysymmetric» B D h13
  have h16 : NC E B D := («lemma:NCorder» B D E h10).2.2.1
  have h17 : NE E B := («lemma:NCdistinct» E B D h16).1
  have h18 : NE E D := («lemma:NCdistinct» E B D h16).2.2.1
  have h19 : NE F A := «lemma:centernotoncircle» J F P Q A h1 h2
  have h20 : NE A F := «lemma:inequalitysymmetric» F A h19
  have h21 : NE F B := «lemma:centernotoncircle» J F P Q B h1 h3
  have h22 : NE B F := «lemma:inequalitysymmetric» F B h21
  have h23 : NE F D := «lemma:centernotoncircle» J F P Q D h1 h4
  have h24 : NE D F := «lemma:inequalitysymmetric» F D h23
  have h25 : NE F E := «lemma:centernotoncircle» J F P Q E h1 h5
  have h26 : NE E F := «lemma:inequalitysymmetric» F E h25
  have h27 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 h2
  have h28 : NE P Q := «axiom:nocollapse» F A P Q h19 h27
  obtain ⟨C, h29⟩ := «lemma:extension» A F P Q h20 h28
  have h30 : BE A F C := h29.1
  have h31 : EE F C P Q := h29.2
  have h32 : ON C J := ⟨P, Q, F, h1, h31, h28⟩
  have h33 : NE A C := («lemma:betweennotequal» A F C h30).2.2
  have h34 : NE C A := «lemma:inequalitysymmetric» A C h33
  have h35 : NE F C := («lemma:betweennotequal» A F C h30).1
  have h36 : NE C F := «lemma:inequalitysymmetric» F C h35
  have h62 : OS A B D C := by
    have hor : (CO B D F) ∨ (¬(CO B D F)) := Classical.byCases (fun h : CO B D F => Or.inl h) (fun h => Or.inr h)
    rcases hor with h38 | h41
    · have h39 : OS A B D C := ⟨F, h30, h38, h9⟩
      exact h39
    · have h44 : NC B D F := by
        have hf : (CO B D F) → False := by
          intro h42
          have h43 : ¬(CO B D F) := h41
          exact h43 h42
        exact nc_of_not_co hf
      have h45 : (SS F A B D) ∨ (OS F B D A) := «lemma:twosides» B D F A h13 h19 h44 h9
      have h60 : OS A B D C := by
        rcases h45 with h47 | h52
        · have h50 : OS A B D C := by
            have hf : (¬(OS A B D C)) → False := by
              intro h48
              have h49 : ¬(SS F A B D) := h7
              exact h49 h47
            exact Classical.byContradiction hf
          exact h50
        · have h53 : OS A B D F := «lemma:oppositesidesymmetric» F B D A h52
          obtain ⟨Z, h54⟩ := id h53
          have h55 : BE A Z F := h54.1
          have h56 : CO B D Z := h54.2.1
          have h57 : BE A Z C := «lemma:3.6b» A Z F C h55 h30
          have h58 : OS A B D C := ⟨Z, h57, h56, h9⟩
          exact h58
      exact h60
  obtain ⟨H, h63⟩ := id h62
  have h64 : BE A H C := h63.1
  have h65 : CO B D H := h63.2.1
  have h66 : IC H J := «proposition:III.02» J F P Q A C H h1 h2 h32 h64
  have h67 : BE B H D := «lemma:III.02converse» J F P Q B D H h1 h28 h3 h4 h13 h65 h66
  have h68 : SS E A B D := («lemma:samesidesymmetric» A E B D h6).1
  have h69 : OS E B D C := «lemma:planeseparation» E A B D C h68 h62
  obtain ⟨K, h70⟩ := id h69
  have h71 : BE E K C := h70.1
  have h72 : CO B D K := h70.2.1
  have h73 : IC K J := «proposition:III.02» J F P Q E C K h1 h5 h32 h71
  have h74 : BE B K D := «lemma:III.02converse» J F P Q B D K h1 h28 h3 h4 h13 h72 h73
  have h75 : NE E C := («lemma:betweennotequal» E K C h71).2.2
  have h76 : NE C E := «lemma:inequalitysymmetric» E C h75
  have h77 : NE B H := («lemma:betweennotequal» B H D h67).2.1
  have h78 : NE H D := («lemma:betweennotequal» B H D h67).1
  have h79 : NE A H := («lemma:betweennotequal» A H C h64).2.1
  have h92 : NE B C := by
    intro h80
    have h81 : C = B := «lemma:equalitysymmetric» B C h80
    have h82 : BE A H B := by subst h80; exact h64
    have h83 : CO A H B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h82))))
    have h84 : CO B H A := («lemma:collinearorder» A H B h83).2.2.2.2
    have h85 : CO B H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h67))))
    have h86 : CO H A D := «lemma:collinear4» B H A D h84 h85 h77
    have h87 : CO H A B := («lemma:collinearorder» A H B h83).1
    have h88 : NE H A := «lemma:inequalitysymmetric» A H h79
    have h89 : CO A D B := «lemma:collinear4» H A D B h86 h87 h88
    have h90 : CO A B D := («lemma:collinearorder» A D B h89).2.2.2.1
    have h91 : NC A B D := h11
    exact nc_co_false h91 h90
  have h106 : NE D C := by
    intro h93
    have h94 : C = D := «lemma:equalitysymmetric» D C h93
    have h95 : BE A H D := by subst h93; exact h64
    have h96 : CO A H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h95))))
    have h97 : CO D H A := («lemma:collinearorder» A H D h96).2.2.2.2
    have h98 : BE D H B := «axiom:betweennesssymmetry» B H D h67
    have h99 : CO D H B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h98))))
    have h100 : NE D H := «lemma:inequalitysymmetric» H D h78
    have h101 : CO H A B := «lemma:collinear4» D H A B h97 h99 h100
    have h102 : CO H A D := («lemma:collinearorder» A H D h96).1
    have h103 : NE H A := «lemma:inequalitysymmetric» A H h79
    have h104 : CO A B D := «lemma:collinear4» H A B D h101 h102 h103
    have h105 : NC A B D := h11
    exact nc_co_false h105 h104
  have h107 : NE C B := «lemma:inequalitysymmetric» B C h92
  have h108 : NE C D := «lemma:inequalitysymmetric» D C h106
  have h109 : EE F A F B := «lemma:radiiequal» J F P Q A B h1 h2 h3
  have h110 : EE F A F C := «lemma:radiiequal» J F P Q A C h1 h2 h32
  have h111 : EE F A F D := «lemma:radiiequal» J F P Q A D h1 h2 h4
  have h112 : EE F B F C := «lemma:radiiequal» J F P Q B C h1 h3 h32
  have h113 : EE F B F D := «lemma:radiiequal» J F P Q B D h1 h3 h4
  have h114 : EE F C F D := «lemma:radiiequal» J F P Q C D h1 h32 h4
  have h115 : EE F C F A := «lemma:radiiequal» J F P Q C A h1 h32 h2
  have h116 : EE F C F B := «lemma:radiiequal» J F P Q C B h1 h32 h3
  have h117 : EE F C F E := «lemma:radiiequal» J F P Q C E h1 h32 h5
  have h118 : EE F E F B := «lemma:radiiequal» J F P Q E B h1 h5 h3
  have h119 : EE F E F C := «lemma:radiiequal» J F P Q E C h1 h5 h32
  have h120 : EE F E F D := «lemma:radiiequal» J F P Q E D h1 h5 h4
  have h121 : EE F D F B := «lemma:radiiequal» J F P Q D B h1 h4 h3
  have h122 : EE F D F C := «lemma:radiiequal» J F P Q D C h1 h4 h32
  have h123 : NC A B C := «lemma:circleNC» F A B C h109 h110 h20 h12 h33 h92
  have h124 : NC A C D := «lemma:circleNC» F A C D h110 h111 h20 h33 h14 h108
  have h125 : NC B C D := «lemma:circleNC» F B C D h112 h113 h22 h92 h13 h108
  have h126 : NC E B C := «lemma:circleNC» F E B C h118 h119 h26 h17 h75 h92
  have h127 : NC E C D := «lemma:circleNC» F E C D h119 h120 h26 h75 h18 h108
  have h128 : NC B C A := («lemma:NCorder» A B C h123).2.1
  have h129 : NC B A C := («lemma:NCorder» A B C h123).1
  have h130 : NC C A D := («lemma:NCorder» A C D h124).1
  have h131 : NC C D A := («lemma:NCorder» A C D h124).2.1
  have h132 : NC C D B := («lemma:NCorder» B C D h125).2.1
  have h133 : NC B E C := («lemma:NCorder» E B C h126).1
  have h134 : NC C E D := («lemma:NCorder» E C D h127).1
  have h135 : NC B C E := («lemma:NCorder» E B C h126).2.1
  have h136 : NC C D E := («lemma:NCorder» E C D h127).2.1
  have h137 : B = B := «cn:equalityreflexive» B
  have h138 : C = C := «cn:equalityreflexive» C
  have h139 : D = D := «cn:equalityreflexive» D
  have h140 : (BE A B B) ∨ (B = B) ∨ (BE A B B) := Or.inr (Or.inl h137)
  have h141 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h137)) h12
  have h142 : (BE A H C) ∨ (C = H) ∨ (BE A C H) := Or.inl h64
  have h143 : RA A C H := «lemma:ray4» A H C (Or.inl h64) h33
  have h144 : (BE A D D) ∨ (D = D) ∨ (BE A D D) := Or.inr (Or.inl h139)
  have h145 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl h139)) h14
  have h146 : EA B A C B A C := «lemma:equalanglesreflexive» B A C h129
  have h147 : EA B A C B A H := «lemma:equalangleshelper» B A C B A C B H h146 h141 h143
  have h148 : EA C A D C A D := «lemma:equalanglesreflexive» C A D h130
  have h149 : EA C A D H A D := «lemma:equalangleshelper» C A D C A D H D h148 h143 h145
  have h150 : AS B A C C A D B A D := ⟨H, h147, h149, h67⟩
  have h151 : (BE E B B) ∨ (B = B) ∨ (BE E B B) := Or.inr (Or.inl h137)
  have h152 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl h137)) h17
  have h153 : (BE E K C) ∨ (C = K) ∨ (BE E C K) := Or.inl h71
  have h154 : RA E C K := «lemma:ray4» E K C (Or.inl h71) h75
  have h155 : (BE E D D) ∨ (D = D) ∨ (BE E D D) := Or.inr (Or.inl h139)
  have h156 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl h139)) h18
  have h157 : EA B E C B E C := «lemma:equalanglesreflexive» B E C h133
  have h158 : EA B E C B E K := «lemma:equalangleshelper» B E C B E C B K h157 h152 h154
  have h159 : EA C E D C E D := «lemma:equalanglesreflexive» C E D h134
  have h160 : EA C E D K E D := «lemma:equalangleshelper» C E D C E D K D h159 h154 h156
  have h161 : AS B E C C E D B E D := ⟨K, h158, h160, h74⟩
  have h162 : CO B C C := Or.inr (Or.inr (Or.inl h138))
  have h163 : SS A A B C := «lemma:samesidereflexive» B C A h128
  have h164 : BE C F A := «axiom:betweennesssymmetry» A F C h30
  have h165 : (BE C F A) ∨ (A = F) ∨ (BE C A F) := Or.inl h164
  have h166 : RA C A F := «lemma:ray4» C F A (Or.inl h164) h34
  have h167 : SS A F B C := «lemma:sameside2» A A B C C F h163 h162 h166
  have h168 : SS F A B C := («lemma:samesidesymmetric» A F B C h167).1
  have h169 : BE C H A := «axiom:betweennesssymmetry» A H C h64
  have h170 : (BE C H A) ∨ (A = H) ∨ (BE C A H) := Or.inl h169
  have h171 : RA C A H := «lemma:ray4» C H A (Or.inl h169) h34
  have h172 : SS A H B C := «lemma:sameside2» A A B C C H h163 h162 h171
  have h173 : CO B B C := Or.inl h137
  have h174 : SS D D B C := «lemma:samesidereflexive» B C D h125
  have h175 : (BE B H D) ∨ (D = H) ∨ (BE B D H) := Or.inl h67
  have h176 : RA B D H := «lemma:ray4» B H D (Or.inl h67) h13
  have h177 : SS D H B C := «lemma:sameside2» D D B C B H h174 h173 h176
  have h178 : SS H D B C := («lemma:samesidesymmetric» D H B C h177).1
  have h179 : SS E E B C := «lemma:samesidereflexive» B C E h135
  have h180 : BE C K E := «axiom:betweennesssymmetry» E K C h71
  have h181 : (BE C K E) ∨ (E = K) ∨ (BE C E K) := Or.inl h180
  have h182 : RA C E K := «lemma:ray4» C K E (Or.inl h180) h76
  have h183 : SS E K B C := «lemma:sameside2» E E B C C K h179 h162 h182
  have h184 : SS K E B C := («lemma:samesidesymmetric» E K B C h183).1
  have h185 : (BE B K D) ∨ (D = K) ∨ (BE B D K) := Or.inl h74
  have h186 : RA B D K := «lemma:ray4» B K D (Or.inl h74) h13
  have h187 : SS D K B C := «lemma:sameside2» D D B C B K h174 h173 h186
  have h188 : SS A D B C := «lemma:samesidetransitive» A H B C D h172 h178
  have h189 : SS A K B C := «lemma:samesidetransitive» A D B C K h188 h187
  have h190 : SS A E B C := «lemma:samesidetransitive» A K B C E h189 h184
  have h191 : EA B A C B E C := «lemma:III.21A» J F P Q A B C E h1 h2 h3 h32 h5 h190 h168
  have h192 : CO C C D := Or.inl h138
  have h193 : SS A A C D := «lemma:samesidereflexive» C D A h131
  have h194 : SS A F C D := «lemma:sameside2» A A C D C F h193 h192 h166
  have h195 : SS F A C D := («lemma:samesidesymmetric» A F C D h194).1
  have h196 : SS A H C D := «lemma:sameside2» A A C D C H h193 h192 h171
  have h197 : CO D C D := Or.inr (Or.inl h139)
  have h198 : CO C D D := («lemma:collinearorder» D C D h197).1
  have h199 : SS B B C D := «lemma:samesidereflexive» C D B h132
  have h200 : BE D H B := «axiom:betweennesssymmetry» B H D h67
  have h201 : (BE D H B) ∨ (B = H) ∨ (BE D B H) := Or.inl h200
  have h202 : RA D B H := «lemma:ray4» D H B (Or.inl h200) h15
  have h203 : SS B H C D := «lemma:sameside2» B B C D D H h199 h198 h202
  have h204 : SS H B C D := («lemma:samesidesymmetric» B H C D h203).1
  have h205 : SS E E C D := «lemma:samesidereflexive» C D E h136
  have h206 : SS E K C D := «lemma:sameside2» E E C D C K h205 h192 h182
  have h207 : SS K E C D := («lemma:samesidesymmetric» E K C D h206).1
  have h208 : BE D K B := «axiom:betweennesssymmetry» B K D h74
  have h209 : (BE D K B) ∨ (B = K) ∨ (BE D B K) := Or.inl h208
  have h210 : RA D B K := «lemma:ray4» D K B (Or.inl h208) h15
  have h211 : SS B K C D := «lemma:sameside2» B B C D D K h199 h198 h210
  have h212 : SS A B C D := «lemma:samesidetransitive» A H C D B h196 h204
  have h213 : SS A K C D := «lemma:samesidetransitive» A B C D K h212 h211
  have h214 : SS A E C D := «lemma:samesidetransitive» A K C D E h213 h207
  have h215 : EA C A D C E D := «lemma:III.21A» J F P Q A C D E h1 h2 h32 h4 h5 h214 h195
  have h216 : EA B A D B E D := «lemma:angleaddition» B A C C A D B A D B E C C E D B E D h150 h191 h215 h161
  exact h216

end Euclid
