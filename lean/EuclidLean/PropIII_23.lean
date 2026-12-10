import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angletrichotomy
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_crossbar
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray1
import EuclidLean.L_ray4
import EuclidLean.L_samenotopposite
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_samesidetransitive
import EuclidLean.Prop10
import EuclidLean.Prop21
import EuclidLean.PropIII_02
import EuclidLean.PropIII_21

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.23» (J F P Q A B C D : 𝕄) (h1 : CI J F P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : SS C D A B) (h6 : EA A D B A C B) :
    ON D J := by
  obtain ⟨x, u, v, h7⟩ := id h5
  have h8 : NC A B C := h7.2.2.2.2.1
  have h9 : NC A B D := h7.2.2.2.2.2
  have h10 : NE A B := («lemma:NCdistinct» A B D h9).1
  have h11 : NE A D := («lemma:NCdistinct» A B D h9).2.2.1
  have h12 : NE B D := («lemma:NCdistinct» A B D h9).2.1
  have h13 : NE D B := «lemma:inequalitysymmetric» B D h12
  obtain ⟨M, h14⟩ := «proposition:10» A B h10
  have h15 : BE A M B := h14.1
  have h16 : IC M J := «proposition:III.02» J F P Q A B M h1 h2 h3 h15
  have h17 : NE A M := («lemma:betweennotequal» A M B h15).2.1
  have h18 : NE M A := «lemma:inequalitysymmetric» A M h17
  have h19 : NE M B := («lemma:betweennotequal» A M B h15).1
  have h20 : A = A := «cn:equalityreflexive» A
  have h21 : CO A B A := Or.inr (Or.inl h20)
  have h22 : CO A B M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h15)))))
  have h23 : B = B := «cn:equalityreflexive» B
  have h24 : CO A B B := Or.inr (Or.inr (Or.inl h23))
  have h25 : NC A M D := «lemma:NChelper» A B D A M h9 h21 h22 h17
  have h26 : NC M A D := («lemma:NCorder» A M D h25).1
  have h27 : NC M D A := («lemma:NCorder» A M D h25).2.1
  have h28 : NC D A B := («lemma:NCorder» A B D h9).2.2.1
  have h29 : NC M B D := «lemma:NChelper» A B D M B h9 h22 h24 h19
  have h30 : NC M D B := («lemma:NCorder» M B D h29).2.2.2.1
  have h31 : NE M D := («lemma:NCdistinct» M D B h30).1
  have h32 : NE D M := «lemma:inequalitysymmetric» M D h31
  obtain ⟨G, h33⟩ := «lemma:extension» D M D M h32 h32
  have h34 : BE D M G := h33.1
  have h35 : NE M G := («lemma:betweennotequal» D M G h34).1
  have h36 : NE G M := «lemma:inequalitysymmetric» M G h35
  obtain ⟨H, K, h37⟩ := «postulate:line-circle» J F P Q M G h1 h16 h36
  have h38 : BE G M K := h37.2.1
  have h39 : ON K J := h37.2.2.2.1
  have h40 : BE G M D := «axiom:betweennesssymmetry» D M G h34
  have h41 : RA M D K := ⟨G, h38, h40⟩
  have h42 : SS D D A B := «lemma:samesidereflexive» A B D h9
  have h43 : CO A M B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
  have h44 : SS D K A B := «lemma:sameside2» D D A B M K h42 h43 h41
  have h45 : SS C K A B := «lemma:samesidetransitive» C D A B K h5 h44
  have h46 : EA A C B A K B := «proposition:III.21» J F P Q C A B K h1 h4 h2 h3 h39 h45
  have h47 : EA A D B A K B := «lemma:equalanglestransitive» A D B A C B A K B h6 h46
  have h48 : EA A K B A D B := «lemma:equalanglessymmetric» A D B A K B h47
  obtain ⟨r, s, t, h49⟩ := id h44
  have h50 : NC A B K := h49.2.2.2.2.2
  have h51 : NE A K := («lemma:NCdistinct» A B K h50).2.2.1
  have h52 : NE B K := («lemma:NCdistinct» A B K h50).2.1
  have h53 : NE K B := «lemma:inequalitysymmetric» B K h52
  have h54 : NC A M K := «lemma:NChelper» A B K A M h50 h21 h22 h17
  have h55 : NC M A K := («lemma:NCorder» A M K h54).1
  have h56 : NC M K A := («lemma:NCorder» A M K h54).2.1
  have h57 : NC K A B := («lemma:NCorder» A B K h50).2.2.1
  have h58 : NC M B K := «lemma:NChelper» A B K M B h50 h22 h24 h19
  have h59 : NC M K B := («lemma:NCorder» M B K h58).2.2.2.1
  have h60 : (BE M K D) ∨ (D = K) ∨ (BE M D K) := «lemma:ray1» M D K h41
  have h197 : ON D J := by
    rcases h60 with h62 | h128 | h131
    · have h126 : ON D J := by
        have hf : (¬(ON D J)) → False := by
          intro h63
          have h64 : NE K D := («lemma:betweennotequal» M K D h62).1
          have h65 : TR M A D := h26
          have h66 : D = D := «cn:equalityreflexive» D
          have h67 : (BE A D D) ∨ (D = D) ∨ (BE A D D) := Or.inr (Or.inl h66)
          have h68 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl h66)) h11
          have h69 : (BE A M B) ∨ (B = M) ∨ (BE A B M) := Or.inl h15
          have h70 : RA A M B := «lemma:ray4» A B M (Or.inr (Or.inr (h15))) h17
          obtain ⟨E, h71⟩ := «lemma:crossbar» M A D K B D h65 h62 h70 h68
          have h72 : RA A K E := h71.1
          have h73 : BE B E D := h71.2
          have h74 : (BE A E K) ∨ (K = E) ∨ (BE A K E) := «lemma:ray1» A K E h72
          have h75 : CO M K D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h62))))
          have h120 : BE A K E := by
            rcases h74 with h77 | h100 | h118
            · have h98 : BE A K E := by
                have hf : (¬(BE A K E)) → False := by
                  intro h78
                  have h79 : BE K E A := «axiom:betweennesssymmetry» A E K h77
                  have h80 : NE K A := «lemma:inequalitysymmetric» A K h51
                  have h81 : (BE K E A) ∨ (A = E) ∨ (BE K A E) := Or.inl h79
                  have h82 : RA K A E := «lemma:ray4» K E A (Or.inl h79) h80
                  have h83 : SS A A M D := «lemma:samesidereflexive» M D A h27
                  have h84 : SS A E M D := «lemma:sameside2» A A M D K E h83 h75 h82
                  have h85 : BE D E B := «axiom:betweennesssymmetry» B E D h73
                  have h86 : (BE D E B) ∨ (B = E) ∨ (BE D B E) := Or.inl h85
                  have h87 : RA D B E := «lemma:ray4» D E B (Or.inl h85) h13
                  have h88 : SS B B M D := «lemma:samesidereflexive» M D B h30
                  have h89 : D = D := «cn:equalityreflexive» D
                  have h90 : CO M D D := Or.inr (Or.inr (Or.inl h89))
                  have h91 : SS B E M D := «lemma:sameside2» B B M D D E h88 h90 h87
                  have h92 : SS E B M D := («lemma:samesidesymmetric» B E M D h91).1
                  have h93 : SS A B M D := «lemma:samesidetransitive» A E M D B h84 h92
                  have h94 : M = M := «cn:equalityreflexive» M
                  have h95 : CO M D M := Or.inr (Or.inl h94)
                  have h96 : OS A M D B := ⟨M, h15, h95, h27⟩
                  have h97 : ¬(OS A M D B) := «lemma:samenotopposite» A B M D h93
                  exact h97 h96
                exact Classical.byContradiction hf
              exact h98
            · have h116 : BE A K E := by
                have hf : (¬(BE A K E)) → False := by
                  intro h101
                  have h102 : BE B K D := by subst h100; exact h73
                  have h103 : CO B K D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h102))))
                  have h104 : CO K D B := («lemma:collinearorder» B K D h103).2.1
                  have h105 : CO K D M := («lemma:collinearorder» M K D h75).2.1
                  have h106 : CO D B M := «lemma:collinear4» K D B M h104 h105 h64
                  have h107 : CO B M D := («lemma:collinearorder» D B M h106).2.1
                  have h108 : CO B M A := («lemma:collinearorder» A B M h22).2.1
                  have h109 : NE B M := «lemma:inequalitysymmetric» M B h19
                  have h110 : CO M D A := «lemma:collinear4» B M D A h107 h108 h109
                  have h111 : CO M A D := («lemma:collinearorder» M D A h110).2.2.2.1
                  have h112 : CO M A B := («lemma:collinearorder» A M B h43).1
                  have h113 : CO A D B := «lemma:collinear4» M A D B h111 h112 h18
                  have h114 : CO A B D := («lemma:collinearorder» A D B h113).2.2.2.1
                  have h115 : NC A B D := h7.2.2.2.2.2
                  exact nc_co_false h115 h114
                exact Classical.byContradiction hf
              exact h116
            · exact h118
          have h121 : TR D A B := h28
          have h122 : BE D E B := «axiom:betweennesssymmetry» B E D h73
          have h123 : AO A D B A K B := («proposition:21» D A B E K h121 h122 h120).2
          have h124 : AO A D B A D B := «lemma:angleorderrespectscongruence» A D B A K B A D B h123 h47
          have h125 : ¬(AO A D B A D B) := «lemma:angletrichotomy» A D B A D B h124
          exact h125 h124
        exact Classical.byContradiction hf
      exact h126
    · have h129 : ON D J := by subst h128; exact h39
      exact h129
    · have h195 : ON D J := by
        have hf : (¬(ON D J)) → False := by
          intro h132
          have h133 : NE D K := («lemma:betweennotequal» M D K h131).1
          have h134 : TR M A K := h55
          have h135 : K = K := «cn:equalityreflexive» K
          have h136 : (BE A K K) ∨ (K = K) ∨ (BE A K K) := Or.inr (Or.inl h135)
          have h137 : RA A K K := «lemma:ray4» A K K (Or.inr (Or.inl h135)) h51
          have h138 : (BE A M B) ∨ (B = M) ∨ (BE A B M) := Or.inl h15
          have h139 : RA A M B := «lemma:ray4» A B M (Or.inr (Or.inr (h15))) h17
          obtain ⟨E, h140⟩ := «lemma:crossbar» M A K D B K h134 h131 h139 h137
          have h141 : RA A D E := h140.1
          have h142 : BE B E K := h140.2
          have h143 : (BE A E D) ∨ (D = E) ∨ (BE A D E) := «lemma:ray1» A D E h141
          have h144 : CO M D K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h131))))
          have h189 : BE A D E := by
            rcases h143 with h146 | h169 | h187
            · have h167 : BE A D E := by
                have hf : (¬(BE A D E)) → False := by
                  intro h147
                  have h148 : BE D E A := «axiom:betweennesssymmetry» A E D h146
                  have h149 : NE D A := «lemma:inequalitysymmetric» A D h11
                  have h150 : (BE D E A) ∨ (A = E) ∨ (BE D A E) := Or.inl h148
                  have h151 : RA D A E := «lemma:ray4» D E A (Or.inl h148) h149
                  have h152 : SS A A M K := «lemma:samesidereflexive» M K A h56
                  have h153 : SS A E M K := «lemma:sameside2» A A M K D E h152 h144 h151
                  have h154 : BE K E B := «axiom:betweennesssymmetry» B E K h142
                  have h155 : (BE K E B) ∨ (B = E) ∨ (BE K B E) := Or.inl h154
                  have h156 : RA K B E := «lemma:ray4» K E B (Or.inl h154) h53
                  have h157 : SS B B M K := «lemma:samesidereflexive» M K B h59
                  have h158 : K = K := «cn:equalityreflexive» K
                  have h159 : CO M K K := Or.inr (Or.inr (Or.inl h158))
                  have h160 : SS B E M K := «lemma:sameside2» B B M K K E h157 h159 h156
                  have h161 : SS E B M K := («lemma:samesidesymmetric» B E M K h160).1
                  have h162 : SS A B M K := «lemma:samesidetransitive» A E M K B h153 h161
                  have h163 : M = M := «cn:equalityreflexive» M
                  have h164 : CO M K M := Or.inr (Or.inl h163)
                  have h165 : OS A M K B := ⟨M, h15, h164, h56⟩
                  have h166 : ¬(OS A M K B) := «lemma:samenotopposite» A B M K h162
                  exact h166 h165
                exact Classical.byContradiction hf
              exact h167
            · have h185 : BE A D E := by
                have hf : (¬(BE A D E)) → False := by
                  intro h170
                  have h171 : BE B D K := by subst h169; exact h142
                  have h172 : CO B D K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h171))))
                  have h173 : CO D K B := («lemma:collinearorder» B D K h172).2.1
                  have h174 : CO D K M := («lemma:collinearorder» M D K h144).2.1
                  have h175 : CO K B M := «lemma:collinear4» D K B M h173 h174 h133
                  have h176 : CO B M K := («lemma:collinearorder» K B M h175).2.1
                  have h177 : CO B M A := («lemma:collinearorder» A B M h22).2.1
                  have h178 : NE B M := «lemma:inequalitysymmetric» M B h19
                  have h179 : CO M K A := «lemma:collinear4» B M K A h176 h177 h178
                  have h180 : CO M A K := («lemma:collinearorder» M K A h179).2.2.2.1
                  have h181 : CO M A B := («lemma:collinearorder» A M B h43).1
                  have h182 : CO A K B := «lemma:collinear4» M A K B h180 h181 h18
                  have h183 : CO A B K := («lemma:collinearorder» A K B h182).2.2.2.1
                  have h184 : NC A B K := h49.2.2.2.2.2
                  exact nc_co_false h184 h183
                exact Classical.byContradiction hf
              exact h185
            · exact h187
          have h190 : TR K A B := h57
          have h191 : BE K E B := «axiom:betweennesssymmetry» B E K h142
          have h192 : AO A K B A D B := («proposition:21» K A B E D h190 h191 h189).2
          have h193 : AO A K B A K B := «lemma:angleorderrespectscongruence» A K B A D B A K B h192 h48
          have h194 : ¬(AO A K B A K B) := «lemma:angletrichotomy» A K B A K B h193
          exact h194 h193
        exact Classical.byContradiction hf
      exact h195
  exact h197

end Euclid
