import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_8_7
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_Playfair
import EuclidLean.L_altitudeofrighttriangle
import EuclidLean.L_betweennesspreserved
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_collinearright
import EuclidLean.L_equaltorightisright
import EuclidLean.L_erectedperpendicularunique
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_rightangleNC
import EuclidLean.L_sameside2
import EuclidLean.L_samesideflip
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_squareparallelogram
import EuclidLean.L_twoperpsparallel
import EuclidLean.Prop12
import EuclidLean.Prop29C
import EuclidLean.Prop34

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:47A» (A B C E D : 𝕄) (h1 : TR A B C) (h2 : RR B A C) (h3 : SQ B C E D) (h4 : OS D C B A) :
    ∃ X Y, (PG B X Y D) ∧ (BE B X C) ∧ (PG X C E Y) ∧ (BE D Y E) ∧ (BE Y X A) ∧ (RR D Y A) := by
  obtain ⟨N, h5⟩ := id h4
  have h6 : BE D N A := h5.1
  have h7 : CO C B N := h5.2.1
  have h8 : RR C A B := «lemma:8.2» B A C h2
  have h9 : NC C A B := «lemma:rightangleNC» C A B h8
  have h10 : NE A B := («lemma:NCdistinct» C A B h9).2.1
  have h11 : NC A B C := h1
  have h12 : NE B C := («lemma:NCdistinct» A B C h11).2.1
  have h13 : EE B C E D := h3.1
  have h14 : NE E D := «axiom:nocollapse» B C E D h12 h13
  have h15 : NE D E := «lemma:inequalitysymmetric» E D h14
  have h16 : OS D C B A := h4
  obtain ⟨q, h17⟩ := id h16
  have h18 : BE D q A := h17.1
  have h19 : CO C B q := h17.2.1
  have h20 : NC C B D := h5.2.2
  have h21 : PG B C E D := «lemma:squareparallelogram» B C E D h3
  have h22 : PR B C E D := h21.1
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h23'⟩ := id h22
  have h23 : ¬(ME B C E D) := h23'.2.2.2.2.2.2.2.2.1
  have h30 : NE A E := by
    intro h24
    have h25 : BE D q E := by subst h24; exact h18
    have h26 : CO D q E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25))))
    have h27 : CO E D q := («lemma:collinearorder» D q E h26).2.2.1
    have h28 : CO B C q := («lemma:collinearorder» C B q h19).1
    have h29 : ME B C E D := ⟨q, h12, h14, h28, h27⟩
    exact h23 h29
  have h45 : NC D E A := by
    have hf : (CO D E A) → False := by
      intro h31
      have h32 : CO D A E := («lemma:collinearorder» D E A h31).2.2.2.1
      have h33 : CO D q A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h18))))
      have h34 : CO D A q := («lemma:collinearorder» D q A h33).2.2.2.1
      have h35 : NE D A := («lemma:betweennotequal» D q A h18).2.2
      have h36 : CO A E q := «lemma:collinear4» D A E q h32 h34 h35
      have h37 : CO q A E := («lemma:collinearorder» A E q h36).2.2.1
      have h38 : CO q A D := («lemma:collinearorder» D q A h33).2.1
      have h39 : NE q A := («lemma:betweennotequal» D q A h18).1
      have h40 : CO A E D := «lemma:collinear4» q A E D h37 h38 h39
      have h41 : CO A E q := («lemma:collinearorder» q A E h37).2.1
      have h42 : CO E D q := «lemma:collinear4» A E D q h40 h41 h30
      have h43 : CO B C q := («lemma:collinearorder» C B q h19).1
      have h44 : ME B C E D := ⟨q, h12, h14, h43, h42⟩
      exact h23 h44
    exact nc_of_not_co hf
  obtain ⟨L, h48⟩ := «proposition:12» D E A h15 h45
  obtain ⟨p, h49⟩ := id h48
  have h50 : CO D E L := h49.2.1
  have h51 : CO D E p := h49.2.2.1
  have h52 : RR p L A := h49.2.2.2
  have h53 : RR A L p := «lemma:8.2» p L A h52
  have h61 : NE B N := by
    intro h54
    have h55 : BE D B A := by subst h54; exact h6
    have h56 : CO D B A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h55))))
    have h57 : RR D B C := h3.2.2.2.1
    have h58 : RR A B C := «lemma:collinearright» D B C A h57 h56 h10
    have h59 : ¬(RR C A B) := «lemma:8.7» A B C h58
    have h60 : RR C A B := «lemma:8.2» B A C h2
    exact h59 h60
  have h62 : PG B C E D := h21
  have h63 : PR B C E D := h62.1
  have h64 : PR B C D E := («lemma:parallelflip» B C E D h63).2.1
  have h65 : PR D E B C := «lemma:parallelsymmetric» B C D E h64
  have h66 : PR D E C B := («lemma:parallelflip» D E B C h65).2.1
  have h67 : NE N B := «lemma:inequalitysymmetric» B N h61
  have h68 : PR D E N B := «lemma:collinearparallel» D E C B N h66 h7 h67
  have h69 : PR D E B N := («lemma:parallelflip» D E N B h68).2.1
  have h70 : TP D E B N := «lemma:paralleldef2B» D E B N h69
  have h71 : SS B N D E := h70.2.2.2
  have h72 : D = D := «cn:equalityreflexive» D
  have h73 : CO D D E := Or.inl h72
  have h74 : NE D N := («lemma:betweennotequal» D N A h6).2.1
  have h75 : RA D N A := «lemma:ray4» D A N (Or.inr (Or.inr (h6))) h74
  have h76 : SS B A D E := «lemma:sameside2» B N D E D A h71 h73 h75
  have h77 : SS B A E D := «lemma:samesideflip» B A D E h76
  have h78 : SS A B E D := («lemma:samesidesymmetric» B A E D h77).1
  have h98 : NE D L := by
    intro h79
    have h80 : RR A D p := by subst h79; exact h53
    have h81 : RR p D A := «lemma:8.2» A D p h80
    have h82 : CO p D E := («lemma:collinearorder» D E p h51).2.2.1
    have h83 : RR E D A := «lemma:collinearright» p D A E h81 h82 h14
    have h84 : RR E D B := h3.2.2.2.2.2.2
    have h85 : SS A B E D := h78
    have h86 : RA D A B := «lemma:erectedperpendicularunique» E D A B h83 h84 h85
    have h87 : CO D A B := «lemma:rayimpliescollinear» D A B h86
    have h88 : CO A D B := («lemma:collinearorder» D A B h87).1
    have h89 : CO D N A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
    have h90 : CO A D N := («lemma:collinearorder» D N A h89).2.2.1
    have h91 : NE D A := («lemma:betweennotequal» D q A h18).2.2
    have h92 : NE A D := «lemma:inequalitysymmetric» D A h91
    have h93 : CO D B N := «lemma:collinear4» A D B N h88 h90 h92
    have h94 : CO N B C := («lemma:collinearorder» C B N h7).2.2.2.2
    have h95 : CO N B D := («lemma:collinearorder» D B N h93).2.2.2.2
    have h96 : CO B C D := «lemma:collinear4» N B C D h94 h95 h67
    have h97 : NC B C D := («lemma:NCorder» C B D h20).1
    exact nc_co_false h97 h96
  have h99 : NE L D := «lemma:inequalitysymmetric» D L h98
  have h100 : PR B C E D := («lemma:parallelflip» B C D E h64).2.1
  have h101 : CO E D L := («lemma:collinearorder» D E L h50).1
  have h102 : PR B C L D := «lemma:collinearparallel» B C E D L h100 h101 h99
  have h103 : PR L D B C := «lemma:parallelsymmetric» B C L D h102
  have h104 : TP B C L D := «lemma:paralleldef2B» B C L D h102
  have h105 : SS L D B C := h104.2.2.2
  have h106 : NC B C D := («lemma:parallelNC» B C D E h64).1
  have h107 : CO B C N := («lemma:collinearorder» C B N h7).1
  have h108 : OS D B C A := ⟨N, h6, h107, h106⟩
  have h109 : OS L B C A := «lemma:planeseparation» L D B C A h105 h108
  obtain ⟨M, h110⟩ := id h109
  have h111 : BE L M A := h110.1
  have h112 : CO B C M := h110.2.1
  have h113 : NE D E := («lemma:NCdistinct» D E A h45).1
  have h114 : NE E D := «lemma:inequalitysymmetric» D E h113
  have h115 : NE L M := («lemma:betweennotequal» L M A h111).2.1
  have h116 : RA L M A := «lemma:ray4» L A M (Or.inr (Or.inr (h111))) h115
  have h117 : RA L A M := «lemma:ray5» L M A h116
  have h118 : RR E D B := h3.2.2.2.2.2.2
  have h119 : RR p L A := h49.2.2.2
  have h120 : CO D E p := h49.2.2.1
  have h121 : CO E D p := («lemma:collinearorder» D E p h120).1
  have h122 : CO E D L := («lemma:collinearorder» D E L h50).1
  have h123 : CO D p L := «lemma:collinear4» E D p L h121 h122 h114
  have h124 : CO p L D := («lemma:collinearorder» D p L h123).2.1
  have h125 : RR D L A := «lemma:collinearright» p L A D h119 h124 h98
  have h126 : RR D L M := «lemma:8.3» D L A M h125 h117
  have h132 : NE B M := by
    intro h127
    have h128 : RR D L B := by subst h127; exact h126
    have h129 : RR L D B := «lemma:collinearright» E D B L h118 h122 h99
    have h130 : RR B D L := «lemma:8.2» L D B h129
    have h131 : ¬(RR B D L) := «lemma:8.7» D L B h128
    exact h131 h130
  have h133 : NE M B := «lemma:inequalitysymmetric» B M h132
  have h134 : PR L D C B := («lemma:parallelflip» L D B C h103).2.1
  have h135 : CO C B M := («lemma:collinearorder» B C M h112).1
  have h136 : PR L D M B := «lemma:collinearparallel» L D C B M h134 h135 h133
  have h137 : PR L D B M := («lemma:parallelflip» L D M B h136).2.1
  have h138 : PR B M L D := «lemma:parallelsymmetric» L D B M h137
  have h139 : PR B M D L := («lemma:parallelflip» B M L D h138).2.1
  have h140 : PR D L B M := «lemma:parallelsymmetric» B M D L h139
  have h141 : TP D L B M := «lemma:paralleldef2B» D L B M h140
  have h142 : SS B M D L := h141.2.2.2
  have h143 : PR B M L D := «lemma:parallelsymmetric» L D B M h137
  have h144 : RR L D B := «lemma:collinearright» E D B L h118 h122 h99
  have h145 : RR B D L := «lemma:8.2» L D B h144
  have h146 : PR B D L M := «lemma:twoperpsparallel» B D L M h145 h126 h142
  have h147 : PR B D M L := («lemma:parallelflip» B D L M h146).2.1
  have h148 : PG B M L D := ⟨h143, h147⟩
  have h149 : PR M L B D := «lemma:parallelsymmetric» B D M L h147
  have h150 : TP M L B D := «lemma:paralleldef2B» M L B D h149
  have h151 : SS B D M L := h150.2.2.2
  have h152 : BE A M L := «axiom:betweennesssymmetry» L M A h111
  have h153 : PR M B L D := («lemma:parallelflip» B M L D h143).1
  have h154 : EA A M B M L D := («proposition:29C» M B L D A h153 h151 h152).1
  have h155 : RR M L D := «lemma:8.2» D L M h126
  have h156 : RR A M B := «lemma:equaltorightisright» M L D A M B h155 h154
  have h157 : B = B := «cn:equalityreflexive» B
  have h158 : CO B C B := Or.inr (Or.inl h157)
  have h159 : BE B M C := «lemma:altitudeofrighttriangle» B A C M B h2 h156 h158 h112
  have h164 : NE M C := by
    intro h160
    have h161 : RR A M B := h156
    have h162 : RR A C B := by subst h160; exact h156
    have h163 : ¬(RR B A C) := «lemma:8.7» A C B h162
    exact h163 h2
  have h181 : NE L E := by
    intro h165
    have h166 : PG B C E D := h21
    have h167 : PR B D C E := h166.2
    have h168 : PR C E B D := «lemma:parallelsymmetric» B D C E h167
    have h169 : PR M E B D := by subst h165; exact h149
    have h170 : PR B D M E := «lemma:parallelsymmetric» M E B D h169
    have h171 : PR B D C E := «lemma:parallelsymmetric» C E B D h168
    have h172 : PR B D E C := («lemma:parallelflip» B D C E h171).2.1
    have h173 : PR B D E M := («lemma:parallelflip» B D M E h170).2.1
    have h174 : CO E C M := «lemma:Playfair» B D E C M h172 h173
    have h175 : CO M C E := («lemma:collinearorder» E C M h174).2.2.2.2
    have h176 : CO M C B := («lemma:collinearorder» C B M h135).2.2.1
    have h177 : NE M C := h164
    have h178 : CO C E B := «lemma:collinear4» M C E B h175 h176 h177
    have h179 : CO B C E := («lemma:collinearorder» C E B h178).2.2.1
    have h180 : NC B C E := («lemma:parallelNC» B C E D h100).1
    exact nc_co_false h180 h179
  have h182 : PR B M L D := h148.1
  have h183 : PR B M D L := («lemma:parallelflip» B M L D h182).2.1
  have h184 : CO D L E := («lemma:collinearorder» E D L h122).2.1
  have h185 : NE E L := «lemma:inequalitysymmetric» L E h181
  have h186 : PR B M E L := «lemma:collinearparallel» B M D L E h183 h184 h185
  have h187 : PR E L B M := «lemma:parallelsymmetric» B M E L h186
  have h188 : CO B M C := («lemma:collinearorder» C B M h135).2.1
  have h189 : NE C M := «lemma:inequalitysymmetric» M C h164
  have h190 : PR E L C M := «lemma:collinearparallel» E L B M C h187 h188 h189
  have h191 : PR C M E L := «lemma:parallelsymmetric» E L C M h190
  have h192 : PR M C E L := («lemma:parallelflip» C M E L h191).1
  have h193 : RR D L M := h126
  have h194 : CO D L E := («lemma:collinearorder» E D L h122).2.1
  have h195 : RR E L M := «lemma:collinearright» D L M E h193 h194 h185
  have h196 : RR M L E := «lemma:8.2» E L M h195
  have h197 : RR C E D := h3.2.2.2.2.2.1
  have h198 : RR D E C := «lemma:8.2» C E D h197
  have h199 : CO D E L := h49.2.1
  have h200 : NE L E := h181
  have h201 : RR L E C := «lemma:collinearright» D E C L h198 h199 h200
  have h202 : PR M C L E := («lemma:parallelflip» M C E L h192).2.1
  have h203 : PR L E M C := «lemma:parallelsymmetric» M C L E h202
  have h204 : TP L E M C := «lemma:paralleldef2B» L E M C h203
  have h205 : SS M C L E := h204.2.2.2
  have h206 : PR M L E C := «lemma:twoperpsparallel» M L E C h196 h201 h205
  have h207 : PR M L C E := («lemma:parallelflip» M L E C h206).2.1
  have h208 : PG M C E L := ⟨h192, h207⟩
  have h209 : EE B M D L := («proposition:34» B M L D h148).2.1
  have h210 : EE M C L E := («proposition:34» M C E L h208).2.1
  have h211 : EE B C D E := («proposition:34» B C E D h62).2.1
  have h212 : BE B M C := h159
  have h213 : BE D L E := «lemma:betweennesspreserved» B M D L C E h209 h211 h210 h212
  have h214 : (PG B M L D) ∧ (BE B M C) ∧ (PG M C E L) ∧ (BE D L E) ∧ (BE L M A) ∧ (RR D L A) := ⟨h148, h159, h208, h213, h111, h125⟩
  exact ⟨M, L, h214⟩

end Euclid
