import EuclidLean.Basic
import EuclidLean.L_3_7b
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearbetween
import EuclidLean.L_collinearorder
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray4
import EuclidLean.Prop27
import EuclidLean.Prop29

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:30A» (A B E F C D G H K : 𝕄) (h1 : PR A B E F) (h2 : PR C D E F) (h3 : BE G H K) (h4 : BE A G B) (h5 : BE E H F) (h6 : BE C K D) (h7 : OS A G H F) (h8 : OS F H K C) :
    PR A B C D := by
  have h9 : PR E F C D := «lemma:parallelsymmetric» C D E F h2
  have h10 : NE G H := («lemma:betweennotequal» G H K h3).2.1
  have h11 : NE H G := «lemma:inequalitysymmetric» G H h10
  obtain ⟨P, h12⟩ := «lemma:extension» H G G H h11 h10
  have h13 : BE H G P := h12.1
  have h14 : BE P G H := «axiom:betweennesssymmetry» H G P h13
  have h15 : BE P G K := «lemma:3.7b» P G H K h14 h3
  obtain ⟨M, h16⟩ := id h7
  obtain ⟨N, h17⟩ := id h8
  have h18 : CO G H M := h16.2.1
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h19'⟩ := id h2
  have h19 : ¬(ME C D E F) := h19'.2.2.2.2.2.2.2.2.1
  obtain ⟨v6_X, h20'⟩ := id h7
  have h20 : NC G H A := h20'.2.2
  have h21 : NE A G := («lemma:betweennotequal» A G B h4).2.1
  have h22 : NE G A := «lemma:inequalitysymmetric» A G h21
  have h23 : NE G H := («lemma:betweennotequal» P G H h14).1
  have h24 : NC A G H := («lemma:NCorder» G H A h20).2.2.1
  have h25 : EA A G H G H F := («proposition:29» A B E F G H P h1 h4 h5 h14 h7).1
  have h26 : A = A := «cn:equalityreflexive» A
  have h27 : RA G A A := «lemma:ray4» G A A (Or.inr (Or.inl h26)) h22
  have h28 : RA G H K := «lemma:ray4» G K H (Or.inr (Or.inr (h3))) h23
  have h29 : NC A G H := h24
  have h30 : EA A G H A G H := «lemma:equalanglesreflexive» A G H h29
  have h31 : EA A G H A G K := «lemma:equalangleshelper» A G H A G H A K h30 h27 h28
  have h32 : EA A G K A G H := «lemma:equalanglessymmetric» A G H A G K h31
  have h33 : EA A G K G H F := «lemma:equalanglestransitive» A G K A G H G H F h32 h25
  have h34 : BE F N C := h17.1
  have h35 : BE C N F := «axiom:betweennesssymmetry» F N C h34
  have h36 : PR E F C D := h9
  have h37 : BE E H F := h5
  have h38 : BE G H K := h3
  have h39 : H = H := «cn:equalityreflexive» H
  have h40 : NC H K F := h17.2.2
  have h41 : NC F H K := («lemma:NCorder» H K F h40).2.2.1
  have h42 : CO E H F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h37))))
  have h43 : CO F H E := («lemma:collinearorder» E H F h42).2.2.2.2
  have h44 : CO F H H := Or.inr (Or.inr (Or.inl h39))
  have h45 : NE E H := («lemma:betweennotequal» E H F h37).2.1
  have h46 : NC E H K := «lemma:NChelper» F H K E H h41 h43 h44 h45
  have h47 : CO E H F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h37))))
  have h48 : CO E H H := Or.inr (Or.inr (Or.inl h39))
  have h49 : NE H F := («lemma:betweennotequal» E H F h37).1
  have h50 : NE F H := «lemma:inequalitysymmetric» H F h49
  have h51 : NC F H K := «lemma:NChelper» E H K F H h46 h47 h48 h50
  have h52 : NC H K F := («lemma:NCorder» F H K h51).2.1
  have h53 : CO H K N := h17.2.1
  have h54 : H = H := «cn:equalityreflexive» H
  have h55 : CO H K H := Or.inr (Or.inl h54)
  have h56 : CO K H N := («lemma:collinearorder» H K N h53).1
  have h57 : ¬(ME C D E F) := h19
  have h58 : BE C N F := h35
  have h59 : BE C K D := h6
  have h60 : BE E H F := h5
  have h61 : CO C K D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h59))))
  have h62 : CO E H F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h60))))
  have h63 : NE C K := («lemma:betweennotequal» C K D h59).2.1
  have h64 : NE C D := («lemma:betweennotequal» C K D h59).2.2
  have h65 : NE H F := («lemma:betweennotequal» E H F h60).1
  have h66 : NE E F := («lemma:betweennotequal» E H F h60).2.2
  have h67 : BE K N H := «lemma:collinearbetween» C K D E H F N h61 h62 h64 h66 h63 h65 h57 h58 h56
  have h68 : NE N H := («lemma:betweennotequal» K N H h67).1
  have h69 : NE H N := «lemma:inequalitysymmetric» N H h68
  have h70 : NC H N F := «lemma:NChelper» H K F H N h52 h55 h53 h69
  have h71 : NC F N H := («lemma:NCorder» H N F h70).2.2.2.2
  have h72 : BE F N C := «axiom:betweennesssymmetry» C N F h58
  have h73 : CO F N C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h72))))
  have h74 : N = N := «cn:equalityreflexive» N
  have h75 : CO F N N := Or.inr (Or.inr (Or.inl h74))
  have h76 : NE C N := («lemma:betweennotequal» C N F h58).2.1
  have h77 : NC C N H := «lemma:NChelper» F N H C N h71 h73 h75 h76
  have h78 : NC H N C := («lemma:NCorder» C N H h77).2.2.2.2
  have h79 : BE H N K := «axiom:betweennesssymmetry» K N H h67
  have h80 : CO H N K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h79))))
  have h81 : CO H N H := Or.inr (Or.inl h54)
  have h82 : NE H K := («lemma:betweennotequal» G H K h38).1
  have h83 : NC H K C := «lemma:NChelper» H N C H K h78 h81 h80 h82
  have h84 : NC H K E := («lemma:NCorder» E H K h46).2.1
  have h85 : SS E C H K := ⟨F, H, N, h55, h53, h60, h58, h84, h83⟩
  have h86 : K = K := «cn:equalityreflexive» K
  have h87 : CO H K K := Or.inr (Or.inr (Or.inl h86))
  have h88 : OS C H K D := ⟨K, h59, h87, h83⟩
  have h89 : OS E H K D := «lemma:planeseparation» E C H K D h85 h88
  have h90 : EA G H F H K D := («proposition:29» E F C D H K G h36 h60 h59 h38 h89).2.1
  have h91 : NC C K H := («lemma:NCorder» H K C h83).2.2.2.2
  have h92 : CO C K D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h59))))
  have h93 : K = K := «cn:equalityreflexive» K
  have h94 : CO C K K := Or.inr (Or.inr (Or.inl h93))
  have h95 : NE K D := («lemma:betweennotequal» C K D h59).1
  have h96 : NE D K := «lemma:inequalitysymmetric» K D h95
  have h97 : NC D K H := «lemma:NChelper» C K H D K h91 h92 h94 h96
  have h98 : NC H K D := («lemma:NCorder» D K H h97).2.2.2.2
  have h99 : EA H K D H K D := «lemma:equalanglesreflexive» H K D h98
  have h100 : D = D := «cn:equalityreflexive» D
  have h101 : RA K D D := «lemma:ray4» K D D (Or.inr (Or.inl h100)) h95
  have h102 : BE K H G := «axiom:betweennesssymmetry» G H K h38
  have h103 : NE K H := («lemma:betweennotequal» K H G h102).2.1
  have h104 : RA K H G := «lemma:ray4» K G H (Or.inr (Or.inr (h102))) h103
  have h105 : EA H K D G K D := «lemma:equalangleshelper» H K D H K D G D h99 h104 h101
  have h106 : EA G H F G K D := «lemma:equalanglestransitive» G H F H K D G K D h90 h105
  have h107 : EA A G K G K D := «lemma:equalanglestransitive» A G K G H F G K D h33 h106
  have h108 : CO G H K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h38))))
  have h109 : NE G H := («lemma:betweennotequal» P G H h14).1
  have h110 : CO H M K := «lemma:collinear4» G H M K h18 h108 h109
  have h111 : CO H K M := («lemma:collinearorder» H M K h110).2.2.2.1
  have h112 : CO H K G := («lemma:collinearorder» G H K h108).2.1
  have h113 : NE H K := («lemma:betweennotequal» G H K h38).1
  have h114 : CO K M G := «lemma:collinear4» H K M G h111 h112 h113
  have h115 : CO G K M := («lemma:collinearorder» K M G h114).2.2.1
  have h116 : CO H K N := h17.2.1
  have h117 : CO H K G := («lemma:collinearorder» G H K h108).2.1
  have h118 : CO K N G := «lemma:collinear4» H K N G h116 h117 h113
  have h119 : CO G K N := («lemma:collinearorder» K N G h118).2.2.1
  have h120 : BE C N F := h35
  have h121 : BE A M F := h16.1
  have h122 : NC A G K := «lemma:equalanglesNC» A G H A G K h31
  have h123 : NC G K A := («lemma:NCorder» A G K h122).2.1
  have h124 : NC H K C := («lemma:NCorder» C K H h91).2.2.2.2
  have h125 : CO H K G := («lemma:collinearorder» G H K h108).2.1
  have h126 : CO H K K := Or.inr (Or.inr (Or.inl h93))
  have h127 : NE G K := («lemma:betweennotequal» P G K h15).1
  have h128 : NC G K C := «lemma:NChelper» H K C G K h124 h125 h126 h127
  have h129 : SS A C G K := ⟨F, M, N, h115, h119, h121, h120, h123, h128⟩
  have h130 : CO G K K := Or.inr (Or.inr (Or.inl h93))
  have h131 : OS C G K D := ⟨K, h59, h130, h128⟩
  have h132 : OS A G K D := «lemma:planeseparation» A C G K D h129 h131
  have h133 : PR A B C D := «proposition:27» A G B C K D h4 h59 h107 h132
  exact h133

end Euclid
