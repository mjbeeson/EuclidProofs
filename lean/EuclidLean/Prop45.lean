import EuclidLean.Basic
import EuclidLean.L_3_7b
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_Playfair
import EuclidLean.L_RTcongruence
import EuclidLean.L_RTsymmetric
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_diagonalsmeet
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_samesidecollinear
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop10
import EuclidLean.Prop14
import EuclidLean.Prop29C
import EuclidLean.Prop30
import EuclidLean.Prop42B
import EuclidLean.Prop44

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:45» (J E N A B D C O R K S : 𝕄) (h1 : NC J E N) (h2 : NC A B D) (h3 : NC C B D) (h4 : BE A O C) (h5 : BE B O D) (h6 : NE R K) (h7 : NC K R S) :
    ∃ X Z U, (PG X K Z U) ∧ (EA X K Z J E N) ∧ (EF X K Z U A B C D) ∧ (RA K R Z) ∧ (SS X S K Z) := by
  have h8 : NE B D := («lemma:NCdistinct» C B D h3).2.1
  obtain ⟨m, h9⟩ := «proposition:10» B D h8
  have h10 : BE B m D := h9.1
  have h11 : EE m B m D := h9.2
  have h12 : EE B m m D := («lemma:congruenceflip» m B m D h11).2.1
  have h13 : MI B m D := ⟨h10, h12⟩
  have h14 : NE B m := («lemma:betweennotequal» B m D h10).2.1
  obtain ⟨P, h15⟩ := «lemma:extension» R K B m h6 h14
  have h16 : BE R K P := h15.1
  have h17 : EE K P B m := h15.2
  have h19 : TR A B D := h2
  have h20 : MI B m D := h13
  have h21 : NC J E N := h1
  have h22 : NE K P := («lemma:betweennotequal» R K P h16).1
  have h23 : NE P K := «lemma:inequalitysymmetric» K P h22
  obtain ⟨H, h24⟩ := «lemma:extension» P K P K h23 h23
  have h25 : BE P K H := h24.1
  have h26 : EE K H P K := h24.2
  have h27 : EE P K K H := «lemma:congruencesymmetric» K H P K h26
  have h28 : MI P K H := ⟨h25, h27⟩
  have h31 : EE P K B m := («lemma:congruenceflip» K P B m h17).2.1
  have h32 : EE K H B m := «lemma:congruencetransitive» K H P K B m h26 h31
  have h33 : EE B m m D := («lemma:congruenceflip» m B m D h11).2.1
  have h34 : EE K H m D := «lemma:congruencetransitive» K H B m m D h32 h33
  have h35 : BE P K R := «axiom:betweennesssymmetry» R K P h16
  have h36 : CO P K H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25))))
  have h37 : CO P K R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h35))))
  have h38 : NE P K := («lemma:betweennotequal» P K R h35).2.1
  have h39 : CO K H R := «lemma:collinear4» P K H R h36 h37 h38
  have h40 : CO R K H := («lemma:collinearorder» K H R h39).2.2.1
  have h41 : NC R K S := («lemma:NCorder» K R S h7).1
  have h42 : K = K := «cn:equalityreflexive» K
  have h43 : CO R K K := Or.inr (Or.inr (Or.inl h42))
  have h44 : NE K H := («lemma:betweennotequal» P K H h25).1
  have h45 : NE H K := «lemma:inequalitysymmetric» K H h44
  have h46 : NC H K S := «lemma:NChelper» R K S H K h41 h40 h43 h45
  have h47 : NC S K H := («lemma:NCorder» H K S h46).2.2.2.2
  obtain ⟨F, G, h48⟩ := «proposition:42B» A B D m J E N P K H S h19 h20 h21 h28 h34 h47
  have h49 : PG F K H G := h48.1
  have h53 : NC D B C := («lemma:NCorder» C B D h3).2.2.2.2
  have h54 : TR D B C := h53
  have h55 : PR F K H G := h49.1
  have h56 : NC K H G := («lemma:parallelNC» F K H G h55).2.2.1
  have h57 : NC H G K := («lemma:NCorder» K H G h56).2.1
  have h58 : NC G H K := («lemma:NCorder» H G K h57).1
  obtain ⟨M, L, e, h59⟩ := «proposition:44» D B C J E N G H K h54 h21 h58
  have h60 : EA G H M J E N := h59.2.1
  have h61 : MI B e C := h59.2.2.2.1
  have h62 : BE B e C := h61.1
  have h63 : PG F K H G := h48.1
  have h64 : PG G H M L := h59.1
  have h65 : EA H K F J E N := h48.2.2.1
  have h66 : EA J E N G H M := «lemma:equalanglessymmetric» G H M J E N h60
  have h67 : EA H K F G H M := «lemma:equalanglestransitive» H K F J E N G H M h65 h66
  have h68 : PR F K H G := h63.1
  have h69 : PR K F H G := («lemma:parallelflip» F K H G h68).1
  have h70 : NE H K := («lemma:NCdistinct» H K S h46).1
  obtain ⟨s, h71⟩ := «lemma:extension» H K H K h70 h70
  have h72 : PR F G K H := h63.2
  have h73 : PR K H F G := «lemma:parallelsymmetric» F G K H h72
  have h74 : TP K H F G := «lemma:paralleldef2B» K H F G h73
  have h75 : SS F G K H := h74.2.2.2
  have h76 : RT F K H K H G := («proposition:29C» K F H G P h69 h75 h25).2
  have h77 : EA G H M H K F := «lemma:equalanglessymmetric» H K F G H M h67
  have h78 : NC H K F := «lemma:equalanglesNC» G H M H K F h77
  have h79 : NC F K H := («lemma:NCorder» H K F h78).2.2.2.2
  have h80 : EA F K H H K F := «lemma:ABCequalsCBA» F K H h79
  have h81 : EA F K H G H M := «lemma:equalanglestransitive» F K H H K F G H M h80 h67
  have h82 : RT G H M K H G := «lemma:RTcongruence» F K H K H G G H M h76 h81
  have h83 : RT K H G G H M := «lemma:RTsymmetric» G H M K H G h82
  have h87 : OS M G H K := h59.2.2.2.2
  have h88 : G = G := «cn:equalityreflexive» G
  have h89 : NE H G := («lemma:NCdistinct» H G K h57).1
  have h90 : RA H G G := «lemma:ray4» H G G (Or.inr (Or.inl h88)) h89
  have h91 : RT K H G G H M := h83
  have h92 : BE K H M := («proposition:14» K H G G M h91 h90 h87).2
  have h96 : NE F K := («lemma:NCdistinct» F K H h79).1
  have h97 : NC G H M := «lemma:equalanglesNC» F K H G H M h81
  have h98 : NE G H := («lemma:NCdistinct» G H M h97).1
  have h99 : PR G H M L := h64.1
  have h100 : NC H M L := («lemma:parallelNC» G H M L h99).2.2.1
  have h101 : NE L M := («lemma:NCdistinct» H M L h100).2.2.2.2.1
  have h102 : K = K := «cn:equalityreflexive» K
  have h103 : H = H := «cn:equalityreflexive» H
  have h104 : M = M := «cn:equalityreflexive» M
  have h105 : CO F K K := Or.inr (Or.inr (Or.inl h102))
  have h106 : CO G H H := Or.inr (Or.inr (Or.inl h103))
  have h107 : CO L M M := Or.inr (Or.inr (Or.inl h104))
  have h108 : BE K H M := h92
  have h109 : PR F K G H := («lemma:parallelflip» F K H G h68).2.1
  have h110 : PR M L G H := «lemma:parallelsymmetric» G H M L h99
  have h111 : PR L M G H := («lemma:parallelflip» M L G H h110).1
  have h112 : PR F K L M := «proposition:30» F K G H L M K H M h109 h111 h108 h105 h106 h107 h96 h98 h101
  have h113 : PR F K M L := («lemma:parallelflip» F K L M h112).2.1
  have h118 : PG F K H G := h48.1
  have h119 : PG G H M L := h59.1
  have h120 : PR F G K H := h118.2
  have h121 : PR G L H M := h119.2
  have h122 : PR F G H K := («lemma:parallelflip» F G K H h120).2.1
  have h123 : CO K H M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h108))))
  have h124 : CO H K M := («lemma:collinearorder» K H M h123).1
  have h125 : NE K M := («lemma:betweennotequal» K H M h108).2.2
  have h126 : NE M K := «lemma:inequalitysymmetric» K M h125
  have h127 : PR F G M K := «lemma:collinearparallel» F G H K M h122 h124 h126
  have h128 : CO H M K := («lemma:collinearorder» K H M h123).2.1
  have h129 : PR G L K M := «lemma:collinearparallel» G L H M K h121 h128 h125
  have h130 : PR G L M K := («lemma:parallelflip» G L K M h129).2.1
  have h131 : PR M K G L := «lemma:parallelsymmetric» G L M K h130
  have h132 : PR M K F G := «lemma:parallelsymmetric» F G M K h127
  have h133 : PR M K G F := («lemma:parallelflip» M K F G h132).2.1
  have h134 : CO G L F := «lemma:Playfair» M K G L F h131 h133
  have h135 : CO G F L := («lemma:collinearorder» G L F h134).2.2.2.1
  have h136 : NC F L M := («lemma:parallelNC» F K L M h112).2.1
  have h137 : NE L F := («lemma:NCdistinct» F L M h136).2.2.2.1
  have h138 : PR M K L F := «lemma:collinearparallel» M K G F L h133 h135 h137
  have h139 : PR L F M K := «lemma:parallelsymmetric» M K L F h138
  have h140 : PR F L K M := («lemma:parallelflip» L F M K h139).2.2
  have h141 : PG F K M L := ⟨h113, h140⟩
  have h142 : EA H K F J E N := h48.2.2.1
  have h143 : NC F K H := («lemma:parallelNC» F K H G h68).1
  have h144 : EA F K H H K F := «lemma:ABCequalsCBA» F K H h143
  have h145 : EA F K H J E N := «lemma:equalanglestransitive» F K H H K F J E N h144 h142
  have h146 : NE K H := («lemma:betweennotequal» P K H h25).1
  have h147 : RA K H M := «lemma:ray4» K M H (Or.inr (Or.inr (h108))) h146
  have h148 : RA K M H := «lemma:ray5» K H M h147
  have h149 : F = F := «cn:equalityreflexive» F
  have h150 : NE K F := («lemma:NCdistinct» H K F h78).2.1
  have h151 : RA K F F := «lemma:ray4» K F F (Or.inr (Or.inl h149)) h150
  have h152 : NC F K M := («lemma:parallelNC» F K M L h113).1
  have h153 : EA F K M F K M := «lemma:equalanglesreflexive» F K M h152
  have h154 : EA F K M F K H := «lemma:equalangleshelper» F K M F K M F H h153 h151 h148
  have h155 : EA F K M J E N := «lemma:equalanglestransitive» F K M F K H J E N h154 h145
  have h156 : EF A B m D F K H G := h48.2.1
  have h157 : EF D B e C G H M L := h59.2.2.1
  have h158 : CO B O D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h159 : CO B D O := («lemma:collinearorder» B O D h158).2.2.2.1
  have h160 : NC B D A := («lemma:NCorder» A B D h2).2.1
  have h161 : OS A B D C := ⟨O, h4, h159, h160⟩
  have h162 : BE K H M := h92
  have h164 : PR G H L M := («lemma:parallelflip» G H M L h99).2.1
  have h165 : TP G H L M := «lemma:paralleldef2B» G H L M h164
  have h166 : SS L M G H := h165.2.2.2
  have h167 : PR F K G H := («lemma:parallelflip» F K H G h68).2.1
  have h168 : PR G H F K := «lemma:parallelsymmetric» F K G H h167
  have h169 : TP G H F K := «lemma:paralleldef2B» G H F K h168
  have h170 : SS F K G H := h169.2.2.2
  have h171 : H = H := «cn:equalityreflexive» H
  have h172 : CO G H H := Or.inr (Or.inr (Or.inl h171))
  have h173 : OS K G H M := ⟨H, h162, h172, h58⟩
  have h174 : OS F G H M := «lemma:planeseparation» F K G H M h170 h173
  have h175 : OS M G H F := «lemma:oppositesidesymmetric» F G H M h174
  have h176 : OS L G H F := «lemma:planeseparation» L M G H F h166 h175
  obtain ⟨t, h177⟩ := id h176
  have h178 : BE L t F := h177.1
  have h179 : CO G H t := h177.2.1
  have h180 : CO F L G := («lemma:collinearorder» G F L h135).2.1
  have h181 : CO L t F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h178))))
  have h182 : CO F L t := («lemma:collinearorder» L t F h181).2.2.1
  have h183 : NE F L := («lemma:NCdistinct» F L M h136).1
  have h184 : CO L G t := «lemma:collinear4» F L G t h180 h182 h183
  have h185 : CO t G L := («lemma:collinearorder» L G t h184).2.2.2.2
  have h186 : CO t G H := («lemma:collinearorder» G H t h179).2.2.1
  have h191 : t = G := by
    have hf : (NE t G) → False := by
      intro h187
      have h188 : CO G L H := «lemma:collinear4» t G L H h185 h186 h187
      have h189 : CO G H L := («lemma:collinearorder» G L H h188).2.2.2.1
      have h190 : NC G H L := h177.2.2
      exact nc_co_false h190 h189
    exact Classical.byContradiction hf
  have h192 : BE L G F := by subst h191; exact h178
  have h193 : BE F G L := «axiom:betweennesssymmetry» L G F h192
  have h194 : PG F K M L := h141
  obtain ⟨j, h195⟩ := «lemma:diagonalsmeet» F K M L h194
  have h196 : BE F j M := h195.1
  have h197 : BE K j L := h195.2
  have h198 : EF A B C D F K M L := «axiom:paste4» A B m D F K H G e C M L O j h156 h157 h4 h5 h162 h193 h10 h62 h196 h197
  have h199 : EF F K M L A B C D := «axiom:EFsymmetric» A B C D F K M L h198
  have h200 : BE P K H := h24.1
  have h201 : BE K H M := h92
  have h202 : BE P K R := h35
  have h203 : BE P K M := «lemma:3.7b» P K H M h200 h201
  have h204 : (BE P K M) ∧ (BE P K R) := ⟨h203, h35⟩
  have h205 : RA K R M := ⟨P, h203, h202⟩
  have h206 : SS S F K H := h48.2.2.2
  have h207 : SS F S K H := («lemma:samesidesymmetric» S F K H h206).1
  have h208 : CO K H M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h201))))
  have h209 : SS F S K M := «lemma:samesidecollinear» F S K H M h207 h208 h125
  have h210 : (PG F K M L) ∧ (EA F K M J E N) ∧ (EF F K M L A B C D) ∧ (RA K R M) ∧ (SS F S K M) := ⟨h141, h155, h199, h205, h209⟩
  exact ⟨F, M, L, h210⟩

end Euclid
