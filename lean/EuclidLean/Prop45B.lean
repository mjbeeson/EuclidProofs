import EuclidLean.Basic
import EuclidLean.L_9_5
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_Playfair
import EuclidLean.L_RTcongruence
import EuclidLean.L_RTsymmetric
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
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
import EuclidLean.Prop14
import EuclidLean.Prop29C
import EuclidLean.Prop30
import EuclidLean.Prop44

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:45B» (J E N A B D C O F K R : 𝕄) (h1 : NC J E N) (h2 : NC A B D) (h3 : NC C B D) (h4 : BE A O C) (h5 : BE B O D) (h6 : NC F K R) :
    ∃ X Y, (PG F K X Y) ∧ (EA F K X J E N) ∧ (EF F K X Y A B C D) ∧ (OS X F K R) := by
  have h7 : TR A B D := h2
  obtain ⟨H, G, m, h8⟩ := «proposition:44» A B D J E N F K R h7 h1 h6
  have h9 : PG F K H G := h8.1
  have h10 : EA F K H J E N := h8.2.1
  have h11 : EF A B m D F K H G := h8.2.2.1
  have h12 : MI B m D := h8.2.2.2.1
  have h13 : OS H F K R := h8.2.2.2.2
  have h14 : (BE B m D) ∧ (EE B m m D) := h12
  have h15 : BE B m D := h14.1
  have h16 : PR F K H G := h9.1
  have h17 : NC F K H := («lemma:parallelNC» F K H G h16).1
  have h18 : NC H K F := («lemma:NCorder» F K H h17).2.2.2.2
  have h19 : EA H K F F K H := «lemma:ABCequalsCBA» H K F h18
  have h20 : EA H K F J E N := «lemma:equalanglestransitive» H K F F K H J E N h19 h10
  have h23 : NC D B C := («lemma:NCorder» C B D h3).2.2.2.2
  have h24 : TR D B C := h23
  have h25 : PR F K H G := h9.1
  have h26 : NC K H G := («lemma:parallelNC» F K H G h25).2.2.1
  have h27 : NC H G K := («lemma:NCorder» K H G h26).2.1
  have h28 : NC G H K := («lemma:NCorder» H G K h27).1
  obtain ⟨M, L, e, h29⟩ := «proposition:44» D B C J E N G H K h24 h1 h28
  have h30 : EA G H M J E N := h29.2.1
  have h31 : MI B e C := h29.2.2.2.1
  have h32 : BE B e C := h31.1
  have h33 : PG F K H G := h8.1
  have h34 : PG G H M L := h29.1
  have h35 : EA H K F J E N := h20
  have h36 : EA J E N G H M := «lemma:equalanglessymmetric» G H M J E N h30
  have h37 : EA H K F G H M := «lemma:equalanglestransitive» H K F J E N G H M h35 h36
  have h38 : PR F K H G := h33.1
  have h39 : PR K F H G := («lemma:parallelflip» F K H G h38).1
  have h40 : NE H K := («lemma:NCdistinct» H K F h18).1
  obtain ⟨s, h41⟩ := «lemma:extension» H K H K h40 h40
  have h42 : BE H K s := h41.1
  have h43 : BE s K H := «axiom:betweennesssymmetry» H K s h42
  have h44 : PR F G K H := h33.2
  have h45 : PR K H F G := «lemma:parallelsymmetric» F G K H h44
  have h46 : TP K H F G := «lemma:paralleldef2B» K H F G h45
  have h47 : SS F G K H := h46.2.2.2
  have h48 : RT F K H K H G := («proposition:29C» K F H G s h39 h47 h43).2
  have h49 : EA G H M H K F := «lemma:equalanglessymmetric» H K F G H M h37
  have h50 : NC H K F := «lemma:equalanglesNC» G H M H K F h49
  have h51 : NC F K H := («lemma:NCorder» H K F h50).2.2.2.2
  have h52 : EA F K H H K F := «lemma:ABCequalsCBA» F K H h51
  have h53 : EA F K H G H M := «lemma:equalanglestransitive» F K H H K F G H M h52 h37
  have h54 : RT G H M K H G := «lemma:RTcongruence» F K H K H G G H M h48 h53
  have h55 : RT K H G G H M := «lemma:RTsymmetric» G H M K H G h54
  have h59 : OS M G H K := h29.2.2.2.2
  have h60 : G = G := «cn:equalityreflexive» G
  have h61 : NE H G := («lemma:NCdistinct» H G K h27).1
  have h62 : RA H G G := «lemma:ray4» H G G (Or.inr (Or.inl h60)) h61
  have h63 : RT K H G G H M := h55
  have h64 : BE K H M := («proposition:14» K H G G M h63 h62 h59).2
  have h68 : NE F K := («lemma:NCdistinct» F K H h51).1
  have h69 : NC G H M := «lemma:equalanglesNC» F K H G H M h53
  have h70 : NE G H := («lemma:NCdistinct» G H M h69).1
  have h71 : PR G H M L := h34.1
  have h72 : NC H M L := («lemma:parallelNC» G H M L h71).2.2.1
  have h73 : NE L M := («lemma:NCdistinct» H M L h72).2.2.2.2.1
  have h74 : K = K := «cn:equalityreflexive» K
  have h75 : H = H := «cn:equalityreflexive» H
  have h76 : M = M := «cn:equalityreflexive» M
  have h77 : CO F K K := Or.inr (Or.inr (Or.inl h74))
  have h78 : CO G H H := Or.inr (Or.inr (Or.inl h75))
  have h79 : CO L M M := Or.inr (Or.inr (Or.inl h76))
  have h80 : BE K H M := h64
  have h81 : PR F K G H := («lemma:parallelflip» F K H G h38).2.1
  have h82 : PR M L G H := «lemma:parallelsymmetric» G H M L h71
  have h83 : PR L M G H := («lemma:parallelflip» M L G H h82).1
  have h84 : PR F K L M := «proposition:30» F K G H L M K H M h81 h83 h80 h77 h78 h79 h68 h70 h73
  have h85 : PR F K M L := («lemma:parallelflip» F K L M h84).2.1
  have h90 : PG F K H G := h8.1
  have h91 : PG G H M L := h29.1
  have h92 : PR F G K H := h90.2
  have h93 : PR G L H M := h91.2
  have h94 : PR F G H K := («lemma:parallelflip» F G K H h92).2.1
  have h95 : CO K H M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h80))))
  have h96 : CO H K M := («lemma:collinearorder» K H M h95).1
  have h97 : NE K M := («lemma:betweennotequal» K H M h80).2.2
  have h98 : NE M K := «lemma:inequalitysymmetric» K M h97
  have h99 : PR F G M K := «lemma:collinearparallel» F G H K M h94 h96 h98
  have h100 : CO H M K := («lemma:collinearorder» K H M h95).2.1
  have h101 : PR G L K M := «lemma:collinearparallel» G L H M K h93 h100 h97
  have h102 : PR G L M K := («lemma:parallelflip» G L K M h101).2.1
  have h103 : PR M K G L := «lemma:parallelsymmetric» G L M K h102
  have h104 : PR M K F G := «lemma:parallelsymmetric» F G M K h99
  have h105 : PR M K G F := («lemma:parallelflip» M K F G h104).2.1
  have h106 : CO G L F := «lemma:Playfair» M K G L F h103 h105
  have h107 : CO G F L := («lemma:collinearorder» G L F h106).2.2.2.1
  have h108 : NC F L M := («lemma:parallelNC» F K L M h84).2.1
  have h109 : NE L F := («lemma:NCdistinct» F L M h108).2.2.2.1
  have h110 : PR M K L F := «lemma:collinearparallel» M K G F L h105 h107 h109
  have h111 : PR L F M K := «lemma:parallelsymmetric» M K L F h110
  have h112 : PR F L K M := («lemma:parallelflip» L F M K h111).2.2
  have h113 : PG F K M L := ⟨h85, h112⟩
  have h114 : EA H K F J E N := h20
  have h115 : NC F K H := («lemma:parallelNC» F K H G h38).1
  have h116 : EA F K H H K F := «lemma:ABCequalsCBA» F K H h115
  have h117 : EA F K H J E N := «lemma:equalanglestransitive» F K H H K F J E N h116 h114
  have h118 : NE K H := («lemma:betweennotequal» s K H h43).1
  have h119 : RA K H M := «lemma:ray4» K M H (Or.inr (Or.inr (h80))) h118
  have h120 : RA K M H := «lemma:ray5» K H M h119
  have h121 : F = F := «cn:equalityreflexive» F
  have h122 : NE K F := («lemma:NCdistinct» H K F h50).2.1
  have h123 : RA K F F := «lemma:ray4» K F F (Or.inr (Or.inl h121)) h122
  have h124 : NC F K M := («lemma:parallelNC» F K M L h85).1
  have h125 : EA F K M F K M := «lemma:equalanglesreflexive» F K M h124
  have h126 : EA F K M F K H := «lemma:equalangleshelper» F K M F K M F H h125 h123 h120
  have h127 : EA F K M J E N := «lemma:equalanglestransitive» F K M F K H J E N h126 h117
  have h128 : EF A B m D F K H G := h8.2.2.1
  have h129 : EF D B e C G H M L := h29.2.2.1
  have h130 : CO B O D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h131 : CO B D O := («lemma:collinearorder» B O D h130).2.2.2.1
  have h132 : NC B D A := («lemma:NCorder» A B D h2).2.1
  have h133 : OS A B D C := ⟨O, h4, h131, h132⟩
  have h134 : BE K H M := h64
  have h136 : PR G H L M := («lemma:parallelflip» G H M L h71).2.1
  have h137 : TP G H L M := «lemma:paralleldef2B» G H L M h136
  have h138 : SS L M G H := h137.2.2.2
  have h139 : PR F K G H := («lemma:parallelflip» F K H G h38).2.1
  have h140 : PR G H F K := «lemma:parallelsymmetric» F K G H h139
  have h141 : TP G H F K := «lemma:paralleldef2B» G H F K h140
  have h142 : SS F K G H := h141.2.2.2
  have h143 : H = H := «cn:equalityreflexive» H
  have h144 : CO G H H := Or.inr (Or.inr (Or.inl h143))
  have h145 : OS K G H M := ⟨H, h134, h144, h28⟩
  have h146 : OS F G H M := «lemma:planeseparation» F K G H M h142 h145
  have h147 : OS M G H F := «lemma:oppositesidesymmetric» F G H M h146
  have h148 : OS L G H F := «lemma:planeseparation» L M G H F h138 h147
  obtain ⟨t, h149⟩ := id h148
  have h150 : BE L t F := h149.1
  have h151 : CO G H t := h149.2.1
  have h152 : CO F L G := («lemma:collinearorder» G F L h107).2.1
  have h153 : CO L t F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h150))))
  have h154 : CO F L t := («lemma:collinearorder» L t F h153).2.2.1
  have h155 : NE F L := («lemma:NCdistinct» F L M h108).1
  have h156 : CO L G t := «lemma:collinear4» F L G t h152 h154 h155
  have h157 : CO t G L := («lemma:collinearorder» L G t h156).2.2.2.2
  have h158 : CO t G H := («lemma:collinearorder» G H t h151).2.2.1
  have h163 : t = G := by
    have hf : (NE t G) → False := by
      intro h159
      have h160 : CO G L H := «lemma:collinear4» t G L H h157 h158 h159
      have h161 : CO G H L := («lemma:collinearorder» G L H h160).2.2.2.1
      have h162 : NC G H L := h149.2.2
      exact nc_co_false h162 h161
    exact Classical.byContradiction hf
  have h164 : BE L G F := by subst h163; exact h150
  have h165 : BE F G L := «axiom:betweennesssymmetry» L G F h164
  have h166 : PG F K M L := h113
  obtain ⟨j, h167⟩ := «lemma:diagonalsmeet» F K M L h166
  have h168 : BE F j M := h167.1
  have h169 : BE K j L := h167.2
  have h170 : EF A B C D F K M L := «axiom:paste4» A B m D F K H G e C M L O j h128 h129 h4 h5 h134 h165 h15 h32 h168 h169
  have h171 : EF F K M L A B C D := «axiom:EFsymmetric» A B C D F K M L h170
  have h172 : RA K M H := «lemma:ray5» K H M h119
  have h173 : K = K := «cn:equalityreflexive» K
  have h174 : CO F K K := Or.inr (Or.inr (Or.inl h173))
  have h175 : OS M F K R := «lemma:9.5» H F K R K M h13 h172 h174
  have h176 : (PG F K M L) ∧ (EA F K M J E N) ∧ (EF F K M L A B C D) ∧ (OS M F K R) := ⟨h113, h127, h171, h175⟩
  exact ⟨M, L, h176⟩

end Euclid
