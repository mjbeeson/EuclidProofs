import EuclidLean.Basic
import EuclidLean.L_3_5b
import EuclidLean.L_3_6b
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearbetween
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_samesidesymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:crisscross» (A C B D : 𝕄) (h1 : PR A C B D) (h2 : ¬(CR A B C D)) :
    CR A D B C := by
  have h3 : PR B D A C := «lemma:parallelsymmetric» A C B D h1
  have h4 : TP B D A C := «lemma:paralleldef2B» B D A C h3
  have h5 : SS A C B D := h4.2.2.2
  have h6 : NC A C B := («lemma:parallelNC» A C B D h1).1
  have h7 : NE A B := («lemma:NCdistinct» A C B h6).2.2.1
  obtain ⟨E, h8⟩ := «lemma:extension» A B A B h7 h7
  have h9 : BE A B E := h8.1
  have h10 : B = B := «cn:equalityreflexive» B
  have h11 : CO B D B := Or.inr (Or.inl h10)
  have h12 : NC A B D := («lemma:parallelNC» A C B D h1).2.1
  have h13 : NC B D A := («lemma:NCorder» A B D h12).2.1
  have h14 : SS C A B D := («lemma:samesidesymmetric» A C B D h5).1
  have h15 : OS A B D E := ⟨B, h9, h11, h13⟩
  have h16 : OS C B D E := «lemma:planeseparation» C A B D E h14 h15
  obtain ⟨F, h17⟩ := id h16
  have h18 : BE C F E := h17.1
  have h19 : CO B D F := h17.2.1
  have h20 : NC B D C := h17.2.2
  have h21 : NE B D := («lemma:NCdistinct» B D C h20).1
  have h22 : NC A B D := («lemma:parallelNC» A C B D h1).2.1
  have h23 : NE A D := («lemma:NCdistinct» A B D h22).2.2.1
  have h24 : NC A C D := («lemma:parallelNC» A C B D h1).2.2.2
  have h25 : NE A C := («lemma:NCdistinct» A C D h24).1
  have h26 : NE C D := («lemma:NCdistinct» A C D h24).2.1
  have h27 : NE C A := «lemma:inequalitysymmetric» A C h25
  have h28 : NC A C B := («lemma:parallelNC» A C B D h1).1
  have h29 : NE C B := («lemma:NCdistinct» A C B h28).2.1
  have h30 : NE B C := «lemma:inequalitysymmetric» C B h29
  have h31 : (B = D) ∨ (B = F) ∨ (D = F) ∨ (BE D B F) ∨ (BE B D F) ∨ (BE B F D) := h19
  have h205 : CR A D B C := by
    rcases h31 with h33 | h38 | h53 | h71 | h115 | h155
    · have h36 : CR A D B C := by
        have hf : (¬(CR A D B C)) → False := by
          intro h34
          have h35 : NE B D := h21
          exact h35 h33
        exact Classical.byContradiction hf
      exact h36
    · have h51 : CR A D B C := by
        have hf : (¬(CR A D B C)) → False := by
          intro h39
          have h40 : CO C F E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h18))))
          have h41 : CO E F C := («lemma:collinearorder» C F E h40).2.2.2.2
          have h42 : NE B E := («lemma:betweennotequal» A B E h9).1
          have h43 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
          have h44 : CO E B A := («lemma:collinearorder» A B E h43).2.2.2.2
          have h45 : CO E F C := («lemma:collinearorder» C F E h40).2.2.2.2
          have h46 : CO E B C := by subst h38; exact h41
          have h47 : NE E B := «lemma:inequalitysymmetric» B E h42
          have h48 : CO B A C := «lemma:collinear4» E B A C h44 h46 h47
          have h49 : CO A C B := («lemma:collinearorder» B A C h48).2.1
          have h50 : NC A C B := («lemma:parallelNC» A C B D h1).1
          exact nc_co_false h50 h49
        exact Classical.byContradiction hf
      exact h51
    · have h54 : NC A C B := («lemma:parallelNC» A C B D h1).1
      have h55 : NC A C F := by subst h53; exact h24
      have h56 : NC C F A := («lemma:NCorder» A C F h55).2.1
      have h57 : CO C F E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h18))))
      have h58 : C = C := «cn:equalityreflexive» C
      have h59 : CO C F C := Or.inr (Or.inl h58)
      have h60 : NE C E := («lemma:betweennotequal» C F E h18).2.2
      have h61 : NC C E A := «lemma:NChelper» C F A C E h56 h59 h57 h60
      have h62 : NC A E C := («lemma:NCorder» C E A h61).2.2.2.2
      obtain ⟨M, h63⟩ := «postulate:Pasch-inner» A B E C F h9 h18 h62
      have h64 : BE A M F := h63.1
      have h65 : BE C M B := h63.2
      have h66 : BE A M D := by subst h53; exact h64
      have h67 : BE B M C := «axiom:betweennesssymmetry» C M B h65
      have h68 : (NE A D) ∧ (NE B C) ∧ (BE A M D) ∧ (BE B M C) := ⟨h23, h30, h66, h67⟩
      have h69 : CR A D B C := ⟨M, h66, h67⟩
      exact h69
    · have h113 : CR A D B C := by
        have hf : (¬(CR A D B C)) → False := by
          intro h72
          have h73 : BE C F E := h17.1
          have h74 : NC D B C := («lemma:NCorder» B D C h20).1
          have h75 : D = D := «cn:equalityreflexive» D
          have h76 : CO D B D := Or.inr (Or.inl h75)
          have h77 : CO D B F := («lemma:collinearorder» B D F h19).1
          have h78 : NE D F := («lemma:betweennotequal» D B F h71).2.2
          have h79 : NC D F C := «lemma:NChelper» D B C D F h74 h76 h77 h78
          have h80 : NC C F D := («lemma:NCorder» D F C h79).2.2.2.2
          have h81 : CO C F E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h73))))
          have h82 : C = C := «cn:equalityreflexive» C
          have h83 : CO C F C := Or.inr (Or.inl h82)
          have h84 : NE C E := («lemma:betweennotequal» C F E h73).2.2
          have h85 : NC C E D := «lemma:NChelper» C F D C E h80 h83 h81 h84
          have h86 : NC E C D := («lemma:NCorder» C E D h85).1
          have h87 : BE E F C := «axiom:betweennesssymmetry» C F E h73
          obtain ⟨M, h88⟩ := «postulate:Pasch-outer» D B F E C h71 h87 h86
          have h89 : BE D M C := h88.1
          have h90 : BE E B M := h88.2
          have h91 : BE C M D := «axiom:betweennesssymmetry» D M C h89
          have h92 : BE M B E := «axiom:betweennesssymmetry» E B M h90
          have h93 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
          have h94 : CO E B M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h90))))
          have h95 : CO E B A := («lemma:collinearorder» A B E h93).2.2.2.2
          have h96 : NE B E := («lemma:betweennotequal» M B E h92).1
          have h97 : NE E B := «lemma:inequalitysymmetric» B E h96
          have h98 : CO B M A := «lemma:collinear4» E B M A h94 h95 h97
          have h99 : CO A B M := («lemma:collinearorder» B M A h98).2.2.1
          have h100 : PR C A B D := («lemma:parallelflip» A C B D h1).1
          obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h101'⟩ := id h100
          have h101 : ¬(ME C A B D) := h101'.2.2.2.2.2.2.2.2.1
          have h102 : A = A := «cn:equalityreflexive» A
          have h103 : CO C A A := Or.inr (Or.inr (Or.inl h102))
          have h104 : B = B := «cn:equalityreflexive» B
          have h105 : CO B B D := Or.inl h104
          have h106 : NE C A := h27
          have h107 : NE B D := h21
          have h108 : CO A B M := h99
          have h109 : BE A M B := «lemma:collinearbetween» C A A B B D M h103 h105 h106 h107 h106 h107 h101 h91 h108
          have h110 : (NE A B) ∧ (NE C D) ∧ (BE A M B) ∧ (BE C M D) := ⟨h7, h26, h109, h91⟩
          have h111 : CR A B C D := ⟨M, h109, h91⟩
          have h112 : ¬(CR A B C D) := h2
          exact h112 h111
        exact Classical.byContradiction hf
      exact h113
    · have h116 : BE C F E := h17.1
      have h117 : NC A C B := («lemma:parallelNC» A C B D h1).1
      have h118 : A = A := «cn:equalityreflexive» A
      have h119 : CO A B A := Or.inr (Or.inl h118)
      have h120 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
      have h121 : NE A E := («lemma:betweennotequal» A B E h9).2.2
      have h122 : NC A B C := («lemma:NCorder» A C B h117).2.2.2.1
      have h123 : NC A E C := «lemma:NChelper» A B C A E h122 h119 h120 h121
      have h124 : CO A E B := («lemma:collinearorder» A B E h120).2.2.2.1
      have h125 : E = E := «cn:equalityreflexive» E
      have h126 : CO A E E := Or.inr (Or.inr (Or.inl h125))
      have h127 : NE B E := («lemma:betweennotequal» A B E h9).1
      have h128 : NC B E C := «lemma:NChelper» A E C B E h123 h124 h126 h127
      have h129 : NC C E B := («lemma:NCorder» B E C h128).2.2.2.2
      obtain ⟨J, h130⟩ := «postulate:Pasch-outer» B D F C E h115 h116 h129
      have h131 : BE B J E := h130.1
      have h132 : BE A B E := h8.1
      have h133 : BE A J E := «lemma:3.5b» A B E J h132 h131
      have h134 : NC A C B := («lemma:parallelNC» A C B D h1).1
      have h135 : NC A B C := («lemma:NCorder» A C B h134).2.2.2.1
      have h136 : CO A J E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h133))))
      have h137 : CO E A B := («lemma:collinearorder» A E B h124).1
      have h138 : CO E A J := («lemma:collinearorder» A J E h136).2.2.1
      have h139 : NE A E := («lemma:betweennotequal» A J E h133).2.2
      have h140 : NE E A := «lemma:inequalitysymmetric» A E h139
      have h141 : CO A B J := «lemma:collinear4» E A B J h137 h138 h140
      have h142 : NE A J := («lemma:betweennotequal» A J E h133).2.1
      have h143 : NC A J C := «lemma:NChelper» A B C A J h135 h119 h141 h142
      have h144 : BE B J E := h130.1
      have h145 : BE A B E := h8.1
      have h146 : BE A B J := «axiom:innertransitivity» A B E J h145 h144
      have h147 : BE C D J := h130.2
      obtain ⟨M, h148⟩ := «postulate:Pasch-inner» A B J C D h146 h147 h143
      have h149 : BE A M D := h148.1
      have h150 : BE C M B := h148.2
      have h151 : BE B M C := «axiom:betweennesssymmetry» C M B h150
      have h152 : (BE A M D) ∧ (BE B M C) := ⟨h149, h151⟩
      have h153 : CR A D B C := ⟨M, h149, h151⟩
      exact h153
    · have h156 : BE D F B := «axiom:betweennesssymmetry» B F D h155
      have h157 : BE E B A := «axiom:betweennesssymmetry» A B E h9
      have h158 : NC A B D := («lemma:parallelNC» A C B D h1).2.1
      have h159 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
      have h160 : A = A := «cn:equalityreflexive» A
      have h161 : CO A B A := Or.inr (Or.inl h160)
      have h162 : NE A E := («lemma:betweennotequal» A B E h9).2.2
      have h163 : NC A E D := «lemma:NChelper» A B D A E h158 h161 h159 h162
      have h164 : NC E A D := («lemma:NCorder» A E D h163).1
      obtain ⟨Q, h165⟩ := «postulate:Pasch-outer» D F B E A h156 h157 h164
      have h166 : BE D Q A := h165.1
      have h167 : BE E F Q := h165.2
      have h168 : BE E F C := «axiom:betweennesssymmetry» C F E h18
      have h169 : CO E F Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h167))))
      have h170 : CO E F C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h168))))
      have h171 : NE F E := («lemma:betweennotequal» C F E h18).1
      have h172 : NE E F := «lemma:inequalitysymmetric» F E h171
      have h173 : CO F Q C := «lemma:collinear4» E F Q C h169 h170 h172
      have h174 : CO F C Q := («lemma:collinearorder» F Q C h173).2.2.2.1
      have h175 : BE A Q D := «axiom:betweennesssymmetry» D Q A h166
      have h176 : PR A C B D := h1
      have h177 : CO B F D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h155))))
      have h178 : CO B D F := («lemma:collinearorder» B F D h177).2.2.2.1
      have h179 : NE F D := («lemma:betweennotequal» B F D h155).1
      have h180 : PR A C F D := «lemma:collinearparallel» A C B D F h176 h178 h179
      obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h181'⟩ := id h180
      have h181 : ¬(ME A C F D) := h181'.2.2.2.2.2.2.2.2.1
      have h182 : C = C := «cn:equalityreflexive» C
      have h183 : F = F := «cn:equalityreflexive» F
      have h184 : CO A C C := Or.inr (Or.inr (Or.inl h182))
      have h185 : CO F F D := Or.inl h183
      have h186 : NE A C := h25
      have h187 : NE F D := h179
      have h188 : CO C F Q := («lemma:collinearorder» F C Q h174).1
      have h189 : BE C Q F := «lemma:collinearbetween» A C C F F D Q h184 h185 h186 h187 h186 h187 h181 h175 h188
      have h190 : NC A C B := («lemma:parallelNC» A C B D h176).1
      have h191 : NC A B C := («lemma:NCorder» A C B h190).2.2.2.1
      have h192 : CO A B A := Or.inr (Or.inl h160)
      have h193 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
      have h194 : NE A E := («lemma:betweennotequal» A B E h9).2.2
      have h195 : NC A E C := «lemma:NChelper» A B C A E h191 h192 h193 h194
      have h196 : BE A B E := h8.1
      have h197 : BE C Q E := «lemma:3.6b» C Q F E h189 h18
      obtain ⟨M, h198⟩ := «postulate:Pasch-inner» A B E C Q h196 h197 h195
      have h199 : BE A M Q := h198.1
      have h200 : BE C M B := h198.2
      have h201 : BE A M D := «lemma:3.6b» A M Q D h199 h175
      have h202 : BE B M C := «axiom:betweennesssymmetry» C M B h200
      have h203 : CR A D B C := ⟨M, h201, h202⟩
      exact h203
  exact h205

end Euclid
