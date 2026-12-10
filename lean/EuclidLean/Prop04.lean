import EuclidLean.Basic
import EuclidLean.L_betweennesspreserved
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_differenceofparts
import EuclidLean.L_equalanglesNC
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_interior5
import EuclidLean.L_layoffunique
import EuclidLean.L_lessthancongruence
import EuclidLean.L_partnotequalwhole
import EuclidLean.L_ray1
import EuclidLean.L_ray2
import EuclidLean.L_ray3
import EuclidLean.L_ray4
import EuclidLean.L_ray5

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:04» (A B a b C c : 𝕄) (h1 : EE A B a b) (h2 : EE A C a c) (h3 : EA B A C b a c) :
    (EE B C b c) ∧ (EA A B C a b c) ∧ (EA A C B a c b) := by
  have h4 : NC b a c := «lemma:equalanglesNC» B A C b a c h3
  obtain ⟨U, V, u, v, h5⟩ := id h3
  have h6 : RA A B U := h5.1
  have h7 : RA a b u := h5.2.2.1
  have h8 : RA a c v := h5.2.2.2.1
  have h9 : EE A V a v := h5.2.2.2.2.2.1
  have h10 : EE U V u v := h5.2.2.2.2.2.2.1
  have h11 : NC B A C := h5.2.2.2.2.2.2.2
  have h12 : NE a b := «lemma:ray2» a b u h7
  have h13 : NE b a := «lemma:inequalitysymmetric» a b h12
  have h16 : NC A B C := by
    have hf : (CO A B C) → False := by
      intro h14
      have h15 : CO B A C := («lemma:collinearorder» A B C h14).1
      exact nc_co_false h11 h15
    exact nc_of_not_co hf
  have h20 : NE A B := by
    intro h17
    have h18 : CO A B C := Or.inl h17
    have h19 : CO B A C := («lemma:collinearorder» A B C h18).1
    exact nc_co_false h11 h19
  have h24 : NE A C := by
    intro h21
    have h22 : CO A B C := Or.inr (Or.inl h21)
    have h23 : CO B A C := («lemma:collinearorder» A B C h22).1
    exact nc_co_false h11 h23
  have h25 : NE C A := «lemma:inequalitysymmetric» A C h24
  have h28 : NE a c := by
    intro h26
    have h27 : CO b a c := Or.inr (Or.inr (Or.inl h26))
    exact nc_co_false h4 h27
  have h29 : NE c a := «lemma:inequalitysymmetric» a c h28
  have h32 : NE b c := by
    intro h30
    have h31 : CO b a c := Or.inr (Or.inl h30)
    exact nc_co_false h4 h31
  have h33 : NE c b := «lemma:inequalitysymmetric» b c h32
  have h37 : NE B C := by
    intro h34
    have h35 : CO A B C := Or.inr (Or.inr (Or.inl h34))
    have h36 : CO B A C := («lemma:collinearorder» A B C h35).1
    exact nc_co_false h11 h36
  have h38 : NE C B := «lemma:inequalitysymmetric» B C h37
  have h39 : (BE A U B) ∨ (B = U) ∨ (BE A B U) := «lemma:ray1» A B U h6
  have h122 : EE B V b v := by
    rcases h39 with h41 | h63 | h97
    · have h42 : EE A U a u := h5.2.2.2.2.1
      have h43 : EE A B a b := h1
      have h44 : EE A U A U := «cn:congruencereflexive» A U
      have h45 : LT A U A B := ⟨U, h41, h44⟩
      have h46 : LT A U a b := «lemma:lessthancongruence» A U A B a b h45 h43
      obtain ⟨w, h47⟩ := id h46
      have h48 : BE a w b := h47.1
      have h49 : EE a w A U := h47.2
      have h50 : EE a w a u := «lemma:congruencetransitive» a w A U a u h49 h42
      have h51 : NE a b := («lemma:betweennotequal» a w b h48).2.2
      have h52 : RA a b w := «lemma:ray4» a w b (Or.inl h48) h51
      have h53 : EE a w a u := «lemma:congruencetransitive» a w A U a u h49 h42
      have h54 : w = u := «lemma:layoffunique» a b w u h52 h7 h53
      have h55 : BE a u b := by subst h54; exact h48
      have h56 : EE U B u b := «lemma:differenceofparts» A U a u B b h42 h43 h41 h55
      have h57 : EE U V u v := h5.2.2.2.2.2.2.1
      have h58 : EE A V a v := h5.2.2.2.2.2.1
      have h59 : EE A U a u := h5.2.2.2.2.1
      have h60 : EE V B v b := «axiom:5-line» U B u b A V a v h56 h58 h57 h41 h55 h59
      have h61 : EE B V b v := («lemma:congruenceflip» V B v b h60).1
      exact h61
    · have h64 : EE U V u v := h5.2.2.2.2.2.2.1
      have h65 : EE B V u v := by subst h63; exact h10
      have h66 : EE a b A B := «lemma:congruencesymmetric» A B a b h1
      have h67 : EE A B A B := «cn:congruencereflexive» A B
      have h68 : EE A B A U := by subst h63; exact h67
      have h69 : EE A U a u := h5.2.2.2.2.1
      have h70 : EE a b A U := «lemma:congruencetransitive» a b A B A U h66 h68
      have h71 : EE a b a u := «lemma:congruencetransitive» a b A U a u h70 h69
      have h72 : (BE a u b) ∨ (b = u) ∨ (BE a b u) := «lemma:ray1» a b u h7
      have h93 : b = u := by
        rcases h72 with h74 | h80 | h82
        · have h78 : b = u := by
            have hf : (NE b u) → False := by
              intro h75
              have h76 : ¬(EE a u a b) := «lemma:partnotequalwhole» a u b h74
              have h77 : EE a u a b := «lemma:congruencesymmetric» a b a u h71
              exact h76 h77
            exact Classical.byContradiction hf
          exact h78
        · exact h80
        · have h91 : b = u := by
            have hf : (NE b u) → False := by
              intro h83
              have h84 : ¬(EE a b a u) := «lemma:partnotequalwhole» a b u h82
              have h85 : EE a b A B := «lemma:congruencesymmetric» A B a b h1
              have h86 : EE A B A B := «cn:congruencereflexive» A B
              have h87 : EE A B A U := by subst h63; exact h67
              have h88 : EE A U a u := h5.2.2.2.2.1
              have h89 : EE A B a u := «lemma:congruencetransitive» A B A U a u h87 h88
              have h90 : EE a b a u := «lemma:congruencetransitive» a b A B a u h85 h89
              exact h84 h90
            exact Classical.byContradiction hf
          exact h91
      have h94 : EE U V u v := h5.2.2.2.2.2.2.1
      have h95 : EE B V b v := by subst h93; exact h65
      exact h95
    · have h98 : EE A U a u := h5.2.2.2.2.1
      have h99 : EE A B A B := «cn:congruencereflexive» A B
      have h100 : LT A B A U := ⟨B, h97, h99⟩
      have h101 : LT A B a u := «lemma:lessthancongruence» A B A U a u h100 h98
      obtain ⟨f, h102⟩ := id h101
      have h103 : BE a f u := h102.1
      have h104 : NE a u := («lemma:betweennotequal» a f u h103).2.2
      have h105 : RA a u f := «lemma:ray4» a f u (Or.inl h103) h104
      have h106 : RA a b u := h5.2.2.1
      have h107 : RA a u b := «lemma:ray5» a b u h106
      have h108 : RA a b f := «lemma:ray3» a u b f h107 h105
      have h109 : EE a f A B := h102.2
      have h110 : EE A B a b := h1
      have h111 : EE a f a b := «lemma:congruencetransitive» a f A B a b h109 h110
      have h112 : f = b := «lemma:layoffunique» a u f b h105 h107 h111
      have h113 : BE a b u := by subst h112; exact h103
      have h114 : EE B U b u := «lemma:differenceofparts» A B a b U u h110 h98 h97 h113
      have h115 : BE a b u := «lemma:betweennesspreserved» A B a b U u h110 h98 h114 h97
      have h116 : EE A B a b := h1
      have h117 : EE B U b u := «lemma:differenceofparts» A B a b U u h116 h98 h97 h115
      have h118 : EE A V a v := h5.2.2.2.2.2.1
      have h119 : EE U V u v := h5.2.2.2.2.2.2.1
      have h120 : EE B V b v := «lemma:interior5» A B U a b u V v h97 h115 h116 h117 h118 h119
      exact h120
  have h123 : RA A C V := h5.2.1
  have h124 : (BE A V C) ∨ (C = V) ∨ (BE A C V) := «lemma:ray1» A C V h123
  have h184 : EE B C b c := by
    rcases h124 with h126 | h148 | h162
    · have h127 : EE A V a v := h5.2.2.2.2.2.1
      have h128 : EE A V A V := «cn:congruencereflexive» A V
      have h129 : LT A V A C := ⟨V, h126, h128⟩
      have h130 : LT A V a c := «lemma:lessthancongruence» A V A C a c h129 h2
      obtain ⟨g, h131⟩ := id h130
      have h132 : BE a g c := h131.1
      have h133 : NE a g := («lemma:betweennotequal» a g c h132).2.1
      have h134 : RA a g c := «lemma:ray4» a c g (Or.inr (Or.inr (h132))) h133
      have h135 : RA a c g := «lemma:ray5» a g c h134
      have h136 : RA a c v := h5.2.2.2.1
      have h137 : EE a g A V := h131.2
      have h138 : EE a g a v := «lemma:congruencetransitive» a g A V a v h137 h127
      have h139 : g = v := «lemma:layoffunique» a c g v h135 h136 h138
      have h140 : BE a v c := by subst h139; exact h132
      have h141 : EE V C v c := «lemma:differenceofparts» A V a v C c h127 h2 h126 h140
      have h142 : EE A B a b := h1
      have h143 : EE A V a v := h5.2.2.2.2.2.1
      have h144 : EE V C v c := h141
      have h145 : EE V B v b := («lemma:congruenceflip» B V b v h122).1
      have h146 : EE B C b c := «axiom:5-line» V C v c A B a b h144 h142 h145 h126 h140 h143
      exact h146
    · have h149 : EE A V a v := h5.2.2.2.2.2.1
      have h150 : EE A C a v := by subst h148; exact h9
      have h151 : EE A C a c := h2
      have h152 : EE a c A C := «lemma:congruencesymmetric» A C a c h151
      have h153 : EE a c a v := «lemma:congruencetransitive» a c A C a v h152 h150
      have h154 : RA a c v := h5.2.2.2.1
      have h155 : NE a c := «lemma:ray2» a c v h154
      have h156 : c = c := «cn:equalityreflexive» c
      have h157 : RA a c c := «lemma:ray4» a c c (Or.inr (Or.inl h156)) h155
      have h158 : c = v := «lemma:layoffunique» a c c v h157 h154 h153
      have h159 : EE B C b v := by subst h148; exact h122
      have h160 : EE B C b c := by subst h158; exact h159
      exact h160
    · have h163 : EE A V a v := h5.2.2.2.2.2.1
      have h164 : EE A C A C := «cn:congruencereflexive» A C
      have h165 : LT A C A V := ⟨C, h162, h164⟩
      have h166 : LT A C a v := «lemma:lessthancongruence» A C A V a v h165 h163
      obtain ⟨g, h167⟩ := id h166
      have h168 : BE a g v := h167.1
      have h169 : EE a g A C := h167.2
      have h170 : NE a g := («lemma:betweennotequal» a g v h168).2.1
      have h171 : RA a g v := «lemma:ray4» a v g (Or.inr (Or.inr (h168))) h170
      have h172 : RA a v g := «lemma:ray5» a g v h171
      have h173 : EE a g a c := «lemma:congruencetransitive» a g A C a c h169 h2
      have h174 : EE a c a g := «lemma:congruencesymmetric» a g a c h173
      have h175 : RA a v c := «lemma:ray5» a c v h8
      have h176 : c = g := «lemma:layoffunique» a v c g h175 h172 h174
      have h177 : BE a c v := by subst h176; exact h168
      have h178 : EE C V c v := «lemma:differenceofparts» A C a c V v h2 h163 h162 h177
      have h179 : EE A B a b := h1
      have h180 : EE V B v b := («lemma:congruenceflip» B V b v h122).1
      have h181 : EE C B c b := «lemma:interior5» A C V a c v B b h162 h177 h2 h178 h179 h180
      have h182 : EE B C b c := («lemma:congruenceflip» C B c b h181).1
      exact h182
  have h185 : A = A := «cn:equalityreflexive» A
  have h186 : C = C := «cn:equalityreflexive» C
  have h187 : a = a := «cn:equalityreflexive» a
  have h188 : c = c := «cn:equalityreflexive» c
  have h189 : B = B := «cn:equalityreflexive» B
  have h190 : b = b := «cn:equalityreflexive» b
  have h191 : NE B A := «lemma:inequalitysymmetric» A B h20
  have h192 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h185)) h191
  have h193 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h186)) h37
  have h194 : RA b a a := «lemma:ray4» b a a (Or.inr (Or.inl h187)) h13
  have h195 : RA b c c := «lemma:ray4» b c c (Or.inr (Or.inl h188)) h32
  have h196 : EE B A b a := («lemma:congruenceflip» A B a b h1).1
  have h197 : EE B C b c := h184
  have h198 : EE A C a c := h2
  have h199 : NC A B C := h16
  have h200 : EA A B C a b c := ⟨A, C, a, c, h192, h193, h194, h195, h196, h197, h198, h199⟩
  have h201 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl h185)) h25
  have h202 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl h189)) h38
  have h203 : RA c a a := «lemma:ray4» c a a (Or.inr (Or.inl h187)) h29
  have h204 : RA c b b := «lemma:ray4» c b b (Or.inr (Or.inl h190)) h33
  have h205 : EE C A c a := («lemma:congruenceflip» A C a c h198).1
  have h206 : EE C B c b := («lemma:congruenceflip» B C b c h197).1
  have h207 : EE A B a b := h1
  have h211 : NC A C B := by
    have hf : (CO A C B) → False := by
      intro h208
      have h209 : CO A B C := («lemma:collinearorder» A C B h208).2.2.2.1
      have h210 : NC A B C := h16
      exact nc_co_false h210 h209
    exact nc_of_not_co hf
  have h212 : EA A C B a c b := ⟨A, B, a, b, h201, h202, h203, h204, h205, h206, h207, h211⟩
  have h213 : (EE B C b c) ∧ (EA A B C a b c) ∧ (EA A C B a c b) := ⟨h184, h200, h212⟩
  exact h213

end Euclid
