import EuclidLean.Basic
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearbetween
import EuclidLean.L_collinearorder
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:parallelcollinear1» (A B c d C : 𝕄) (h1 : TP A B c d) (h2 : BE C c d) :
    TP A B C d := by
  have h3 : NE C c := («lemma:betweennotequal» C c d h2).2.1
  have h4 : NE c d := («lemma:betweennotequal» C c d h2).1
  have h5 : NE C d := («lemma:betweennotequal» C c d h2).2.2
  have h6 : (NE A B) ∧ (NE c d) ∧ (¬(ME A B c d)) ∧ (SS c d A B) := h1
  have h7 : NE A B := h6.1
  have h8 : NE c d := h4
  have h9 : SS c d A B := h6.2.2.2
  obtain ⟨q, p, r, h10⟩ := id h9
  have h11 : CO A B p := h10.1
  have h12 : CO A B r := h10.2.1
  have h13 : BE c p q := h10.2.2.1
  have h14 : BE d r q := h10.2.2.2.1
  have h15 : NC A B c := h10.2.2.2.2.1
  have h16 : NC A B d := h10.2.2.2.2.2
  have h17 : BE q r d := «axiom:betweennesssymmetry» d r q h14
  have h18 : CO C c d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  have h19 : CO c d C := («lemma:collinearorder» C c d h18).2.1
  have h20 : BE d c C := «axiom:betweennesssymmetry» C c d h2
  have h21 : BE q r d := h17
  have h22 : BE q p c := «axiom:betweennesssymmetry» c p q h13
  have h32 : NE p r := by
    intro h23
    have h24 : CO q r d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21))))
    have h25 : CO q p c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22))))
    have h26 : CO q p d := by subst h23; exact h24
    have h27 : NE q p := («lemma:betweennotequal» q p c h22).2.1
    have h28 : CO p c d := «lemma:collinear4» q p c d h25 h26 h27
    have h29 : CO c d p := («lemma:collinearorder» p c d h28).2.1
    have h30 : ME A B c d := ⟨p, h7, h8, h11, h29⟩
    have h31 : ¬(ME A B c d) := h6.2.2.1
    exact h31 h30
  have h33 : CO q p c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22))))
  have h94 : NC q d C := by
    have hf : (CO q d C) → False := by
      intro h34
      have h35 : CO d c C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h20))))
      have h36 : CO C d c := («lemma:collinearorder» d c C h35).2.2.1
      have h37 : CO C d q := («lemma:collinearorder» q d C h34).2.2.2.2
      have h38 : NE C d := («lemma:betweennotequal» C c d h2).2.2
      have h39 : CO d c q := «lemma:collinear4» C d c q h36 h37 h38
      have h40 : CO c q d := («lemma:collinearorder» d c q h39).2.1
      have h41 : CO c q p := («lemma:collinearorder» q p c h33).2.2.1
      have h42 : NE q c := («lemma:betweennotequal» q p c h22).2.2
      have h43 : NE c q := «lemma:inequalitysymmetric» q c h42
      have h44 : CO q d p := «lemma:collinear4» c q d p h40 h41 h43
      have h45 : CO q r d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21))))
      have h46 : CO q d r := («lemma:collinearorder» q r d h45).2.2.2.1
      have h47 : NE q d := («lemma:betweennotequal» q r d h21).2.2
      have h48 : CO d p r := «lemma:collinear4» q d p r h44 h46 h47
      have h49 : CO A B p := h10.1
      have h50 : CO A B r := h10.2.1
      have h51 : CO B p r := «lemma:collinear4» A B p r h49 h50 h7
      have h52 : CO B A p := («lemma:collinearorder» A B p h49).1
      have h53 : CO B p A := («lemma:collinearorder» A B p h49).2.1
      have h54 : CO B A r := («lemma:collinearorder» A B r h50).1
      have h55 : NE B A := «lemma:inequalitysymmetric» A B h7
      have h56 : CO A p r := «lemma:collinear4» B A p r h52 h54 h55
      have h82 : B = p := by
        have hf : (NE B p) → False := by
          intro h57
          have h58 : CO p r A := «lemma:collinear4» B p r A h51 h53 h57
          have h59 : CO p r d := («lemma:collinearorder» d p r h48).2.1
          have h60 : CO r A d := «lemma:collinear4» p r A d h58 h59 h32
          have h61 : CO r A B := («lemma:collinearorder» A B r h50).2.2.1
          have h66 : r = A := by
            have hf : (NE r A) → False := by
              intro h62
              have h63 : CO A d B := «lemma:collinear4» r A d B h60 h61 h62
              have h64 : CO A B d := («lemma:collinearorder» A d B h63).2.2.2.1
              have h65 : NC A B d := h10.2.2.2.2.2
              exact nc_co_false h65 h64
            exact Classical.byContradiction hf
          have h67 : CO p A d := by subst h66; exact h59
          have h68 : CO p A B := («lemma:collinearorder» B p A h53).2.1
          have h72 : p = A := by
            have hf : (NE p A) → False := by
              intro h69
              have h70 : CO A d B := «lemma:collinear4» p A d B h67 h68 h69
              have h71 : CO A B d := («lemma:collinearorder» A d B h70).2.2.2.1
              exact nc_co_false h16 h71
            exact Classical.byContradiction hf
          have h73 : r = p := «cn:equalitytransitive» r A p h66 h72
          have h74 : CO q p c := h33
          have h75 : CO q r d := h45
          have h76 : CO q p d := by subst h73; exact h45
          have h77 : NE q p := («lemma:betweennotequal» q p c h22).2.1
          have h78 : CO p c d := «lemma:collinear4» q p c d h74 h76 h77
          have h79 : CO c d p := («lemma:collinearorder» p c d h78).2.1
          have h80 : ME A B c d := ⟨p, h7, h8, h49, h79⟩
          have h81 : ¬(ME A B c d) := h6.2.2.1
          exact h81 h80
        exact Classical.byContradiction hf
      have h83 : CO r A B := («lemma:collinearorder» A B r h50).2.2.1
      have h84 : CO d B r := by subst h82; exact h48
      have h85 : CO r B d := («lemma:collinearorder» d B r h84).2.2.2.2
      have h86 : CO r B A := («lemma:collinearorder» B A r h54).2.2.1
      have h90 : r = B := by
        have hf : (NE r B) → False := by
          intro h87
          have h88 : CO B d A := «lemma:collinear4» r B d A h85 h86 h87
          have h89 : CO A B d := («lemma:collinearorder» B d A h88).2.2.1
          exact nc_co_false h16 h89
        exact Classical.byContradiction hf
      have h91 : p = B := «lemma:equalitysymmetric» B p h82
      have h92 : p = r := «cn:equalitytransitive» p B r h91 h90
      have h93 : NE p r := h32
      exact h93 h92
    exact nc_of_not_co hf
  obtain ⟨E, h95⟩ := «postulate:Pasch-inner» q r d C c h21 h2 h94
  have h96 : BE q E c := h95.1
  have h97 : CO q E c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h96))))
  have h98 : CO q c p := («lemma:collinearorder» q p c h33).2.2.2.1
  have h99 : CO q c E := («lemma:collinearorder» q E c h97).2.2.2.1
  have h100 : NE q c := («lemma:betweennotequal» q E c h96).2.2
  have h101 : CO c p E := «lemma:collinear4» q c p E h98 h99 h100
  have h102 : NE r p := «lemma:inequalitysymmetric» p r h32
  obtain ⟨J, h103⟩ := «lemma:extension» r p r p h102 h102
  have h104 : BE r p J := h103.1
  have h105 : BE J p r := «axiom:betweennesssymmetry» r p J h104
  have h106 : CO J p r := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h105))))
  have h107 : NE J r := («lemma:betweennotequal» J p r h105).2.2
  have h108 : NE p r := («lemma:betweennotequal» J p r h105).1
  have h109 : NE J p := («lemma:betweennotequal» J p r h105).2.1
  have h110 : BE C E r := h95.2
  have h111 : CO A B p := h10.1
  have h112 : CO A B r := h10.2.1
  have h113 : CO B p r := «lemma:collinear4» A B p r h111 h112 h7
  have h114 : CO B A p := («lemma:collinearorder» A B p h111).1
  have h115 : CO B A r := («lemma:collinearorder» A B r h112).1
  have h116 : NE B A := «lemma:inequalitysymmetric» A B h7
  have h117 : CO A p r := «lemma:collinear4» B A p r h114 h115 h116
  have h118 : CO p r A := («lemma:collinearorder» A p r h117).2.1
  have h119 : CO p r B := («lemma:collinearorder» B p r h113).2.1
  have h146 : ¬(ME C d J r) := by
    intro h120
    obtain ⟨K, h121⟩ := id h120
    have h122 : NE C d := h5
    have h123 : NE J r := h107
    have h124 : CO C d K := h121.2.2.1
    have h125 : CO J r K := h121.2.2.2
    have h126 : CO C c d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
    have h127 : CO C d c := («lemma:collinearorder» C c d h126).2.2.2.1
    have h128 : NE c d := («lemma:betweennotequal» C c d h2).1
    have h129 : NE d c := «lemma:inequalitysymmetric» c d h128
    have h130 : CO d c K := «lemma:collinear4» C d c K h127 h124 h122
    have h131 : CO c d K := («lemma:collinearorder» d c K h130).1
    have h132 : CO r J p := («lemma:collinearorder» J p r h106).2.2.1
    have h133 : NE r J := («lemma:betweennotequal» r p J h104).2.2
    have h134 : CO r J K := («lemma:collinearorder» J r K h125).1
    have h135 : CO J p K := «lemma:collinear4» r J p K h132 h134 h133
    have h136 : CO J p r := («lemma:collinearorder» r J p h132).2.1
    have h137 : NE p J := («lemma:betweennotequal» r p J h104).1
    have h138 : NE J p := «lemma:inequalitysymmetric» p J h137
    have h139 : CO p K r := «lemma:collinear4» J p K r h135 h136 h138
    have h140 : CO p r K := («lemma:collinearorder» p K r h139).2.2.2.1
    have h141 : CO p r A := h118
    have h142 : CO p r B := h119
    have h143 : CO A B K := «lemma:collinear5» p r A B K h108 h141 h142 h140
    have h144 : ME A B c d := ⟨K, h7, h128, h143, h131⟩
    have h145 : ¬(ME A B c d) := h6.2.2.1
    exact h145 h144
  have h147 : BE c E p := «lemma:collinearbetween» C c d J p r E h18 h106 h5 h107 h3 h108 h146 h110 h101
  have h148 : BE p E c := «axiom:betweennesssymmetry» c E p h147
  have h149 : BE q p E := «axiom:innertransitivity» q p c E h22 h148
  have h150 : NE p r := h32
  have h151 : NC p r c := «lemma:NChelper» A B c p r h15 h111 h112 h150
  have h152 : NC p c r := («lemma:NCorder» p r c h151).2.2.2.1
  have h153 : CO q p c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22))))
  have h154 : CO p c q := («lemma:collinearorder» q p c h153).2.1
  have h155 : c = c := «cn:equalityreflexive» c
  have h156 : CO p c c := Or.inr (Or.inr (Or.inl h155))
  have h157 : NE q c := («lemma:betweennotequal» q E c h96).2.2
  have h158 : NC q c r := «lemma:NChelper» p c r q c h152 h154 h156 h157
  have h159 : NC q r c := («lemma:NCorder» q c r h158).2.2.2.1
  have h160 : NE q d := («lemma:betweennotequal» q r d h21).2.2
  have h161 : q = q := «cn:equalityreflexive» q
  have h162 : CO d c C := («lemma:collinearorder» c d C h19).1
  have h163 : NE C d := («lemma:betweennotequal» C c d h2).2.2
  have h164 : NE d C := «lemma:inequalitysymmetric» C d h163
  have h165 : NC d q C := («lemma:NCorder» q d C h94).1
  have h166 : CO q r d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21))))
  have h167 : CO d q r := («lemma:collinearorder» q r d h166).2.2.1
  have h168 : CO d q q := Or.inr (Or.inr (Or.inl h161))
  have h175 : NE r C := by
    intro h169
    have h170 : CO c d C := h19
    have h171 : CO A B r := h10.2.1
    have h172 : CO A B C := by subst h169; exact h12
    have h173 : ME A B c d := ⟨C, h7, h8, h172, h170⟩
    have h174 : ¬(ME A B c d) := h6.2.2.1
    exact h174 h173
  have h179 : NE r q := by
    intro h176
    have h177 : CO r q c := Or.inl h176
    have h178 : CO q r c := («lemma:collinearorder» r q c h177).1
    exact nc_co_false h159 h178
  have h180 : NC r q C := «lemma:NChelper» d q C r q h165 h167 h168 h179
  have h181 : NC r C q := («lemma:NCorder» r q C h180).2.2.2.1
  have h182 : BE r E C := «axiom:betweennesssymmetry» C E r h110
  have h183 : BE q p E := h149
  obtain ⟨F, h184⟩ := «postulate:Pasch-outer» q p E r C h183 h182 h181
  have h185 : BE q F C := h184.1
  have h186 : BE C F q := «axiom:betweennesssymmetry» q F C h185
  have h187 : BE r p F := h184.2
  have h188 : CO r p F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h187))))
  have h189 : CO r p A := («lemma:collinearorder» p r A h118).1
  have h190 : CO r p B := («lemma:collinearorder» p r B h119).1
  have h191 : CO A B F := «lemma:collinear5» r p A B F h102 h189 h190 h188
  have h192 : NC q C r := («lemma:NCorder» r q C h180).2.1
  have h193 : CO q F C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h185))))
  have h194 : CO q C F := («lemma:collinearorder» q F C h193).2.2.2.1
  have h195 : C = C := «cn:equalityreflexive» C
  have h196 : CO q C C := Or.inr (Or.inr (Or.inl h195))
  have h197 : NE F C := («lemma:betweennotequal» q F C h185).1
  have h198 : NC F C r := «lemma:NChelper» q C r F C h192 h194 h196 h197
  have h199 : NC F r C := («lemma:NCorder» F C r h198).2.2.2.1
  have h200 : CO A B r := h10.2.1
  have h201 : CO A B p := h10.1
  have h202 : CO p r A := («lemma:collinearorder» r p A h189).1
  have h203 : CO p r F := («lemma:collinearorder» r p F h188).1
  have h204 : NE p r := («lemma:betweennotequal» J p r h105).1
  have h205 : CO r A F := «lemma:collinear4» p r A F h202 h203 h204
  have h206 : CO F r A := («lemma:collinearorder» r A F h205).2.2.1
  have h207 : CO B A r := («lemma:collinearorder» A B r h200).1
  have h208 : CO B A p := («lemma:collinearorder» A B p h201).1
  have h209 : CO A B r := («lemma:collinearorder» B A r h207).1
  have h210 : CO A B p := («lemma:collinearorder» B A p h208).1
  have h211 : CO p r B := («lemma:collinearorder» r p B h190).1
  have h212 : CO r B F := «lemma:collinear4» p r B F h211 h203 h204
  have h213 : CO F r B := («lemma:collinearorder» r B F h212).2.2.1
  have h214 : NC A B C := «lemma:NChelper» F r C A B h199 h206 h213 h7
  have h215 : SS C d A B := ⟨q, F, r, h191, h209, h186, h14, h214, h16⟩
  have h227 : ¬(ME A B C d) := by
    intro h216
    obtain ⟨K, h217⟩ := id h216
    have h218 : NE A B := h6.1
    have h219 : CO A B K := h217.2.2.1
    have h220 : CO C d K := h217.2.2.2
    have h221 : CO C d c := («lemma:collinearorder» d c C h162).2.2.1
    have h222 : NE C d := («lemma:betweennotequal» C c d h2).2.2
    have h223 : CO d c K := «lemma:collinear4» C d c K h221 h220 h222
    have h224 : CO c d K := («lemma:collinearorder» d c K h223).1
    have h225 : ME A B c d := ⟨K, h218, h8, h219, h224⟩
    have h226 : ¬(ME A B c d) := h6.2.2.1
    exact h226 h225
  have h228 : NE C d := («lemma:betweennotequal» C c d h2).2.2
  have h229 : TP A B C d := ⟨h7, h228, h227, h215⟩
  exact h229

end Euclid
