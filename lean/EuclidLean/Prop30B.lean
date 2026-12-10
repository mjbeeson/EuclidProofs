import EuclidLean.Basic
import EuclidLean.L_3_5b
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop28A
import EuclidLean.Prop29

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:30B» (A B E F C D G K H : 𝕄) (h1 : PR A B E F) (h2 : PR C D E F) (h3 : BE G K H) (h4 : BE A G B) (h5 : BE E H F) (h6 : BE C K D) (h7 : OS A G H F) (h8 : OS C K H F) :
    PR A B C D := by
  have h9 : NE G H := («lemma:betweennotequal» G K H h3).2.2
  have h10 : NE H G := «lemma:inequalitysymmetric» G H h9
  have h11 : NE K H := («lemma:betweennotequal» G K H h3).1
  have h12 : NE H K := «lemma:inequalitysymmetric» K H h11
  obtain ⟨P, h13⟩ := «lemma:extension» H G G H h10 h9
  have h14 : BE H G P := h13.1
  have h15 : BE P G H := «axiom:betweennesssymmetry» H G P h14
  have h16 : EA A G H G H F := («proposition:29» A B E F G H P h1 h4 h5 h15 h7).1
  have h17 : BE P K H := «lemma:3.5b» P G H K h15 h3
  have h18 : EA C K H K H F := («proposition:29» C D E F K H P h2 h6 h5 h17 h8).1
  have h19 : BE H K G := «axiom:betweennesssymmetry» G K H h3
  have h20 : RA H K G := «lemma:ray4» H G K (Or.inr (Or.inr (h19))) h12
  have h21 : RA H G K := «lemma:ray5» H K G h20
  have h22 : F = F := «cn:equalityreflexive» F
  have h23 : NE H F := («lemma:betweennotequal» E H F h5).1
  have h24 : RA H F F := «lemma:ray4» H F F (Or.inr (Or.inl h22)) h23
  have h25 : EA A G H K H F := «lemma:equalangleshelper» A G H G H F K F h16 h21 h24
  have h26 : EA K H F A G H := «lemma:equalanglessymmetric» A G H K H F h25
  have h27 : EA C K H A G H := «lemma:equalanglestransitive» C K H K H F A G H h18 h26
  have h28 : NE G H := («lemma:betweennotequal» P G H h15).1
  have h29 : RA G H K := «lemma:ray4» G K H (Or.inl h3) h28
  have h30 : NE A G := («lemma:betweennotequal» A G B h4).2.1
  have h31 : NE G A := «lemma:inequalitysymmetric» A G h30
  have h32 : A = A := «cn:equalityreflexive» A
  have h33 : RA G A A := «lemma:ray4» G A A (Or.inr (Or.inl h32)) h31
  have h34 : EA C K H A G K := «lemma:equalangleshelper» C K H A G H A K h27 h33 h29
  have h35 : EA H K C K G A := «lemma:equalanglesflip» C K H A G K h34
  have h36 : OS A G H F := h7
  have h37 : OS C K H F := h8
  obtain ⟨M, h38⟩ := id h36
  obtain ⟨m, h39⟩ := id h37
  have h40 : BE A M F := h38.1
  have h41 : CO G H M := h38.2.1
  have h42 : NC G H A := h38.2.2
  have h43 : BE C m F := h39.1
  have h44 : CO K H m := h39.2.1
  have h45 : CO G K H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h46 : CO H G K := («lemma:collinearorder» G K H h45).2.2.1
  have h47 : CO H G M := («lemma:collinearorder» G H M h41).1
  have h48 : NE H G := («lemma:betweennotequal» H G P h14).2.1
  have h49 : CO G K M := «lemma:collinear4» H G K M h46 h47 h48
  have h50 : CO K G M := («lemma:collinearorder» G K M h49).1
  have h51 : CO H K m := («lemma:collinearorder» K H m h44).1
  have h52 : CO H K G := («lemma:collinearorder» H G K h46).2.2.2.1
  have h53 : NE H K := («lemma:betweennotequal» H K G h19).2.1
  have h54 : CO K m G := «lemma:collinear4» H K m G h51 h52 h53
  have h55 : CO K G m := («lemma:collinearorder» K m G h54).2.2.2.1
  have h56 : CO G H K := («lemma:collinearorder» H G K h46).1
  have h57 : G = G := «cn:equalityreflexive» G
  have h58 : CO G H G := Or.inr (Or.inl h57)
  have h59 : NE G K := («lemma:betweennotequal» G K H h3).2.1
  have h60 : NC G K A := «lemma:NChelper» G H A G K h42 h58 h56 h59
  have h61 : NC K G A := («lemma:NCorder» G K A h60).1
  have h62 : NC K H C := h39.2.2
  have h63 : CO K H G := («lemma:collinearorder» H K G h52).1
  have h64 : K = K := «cn:equalityreflexive» K
  have h65 : CO K H K := Or.inr (Or.inl h64)
  have h66 : NE G K := («lemma:betweennotequal» G K H h3).2.1
  have h67 : NE K G := «lemma:inequalitysymmetric» G K h66
  have h68 : NC K G C := «lemma:NChelper» K H C K G h62 h65 h63 h67
  have h69 : (CO K G M) ∧ (CO K G m) ∧ (BE A M F) ∧ (BE C m F) ∧ (NC K G A) ∧ (NC K G C) := ⟨h50, h55, h40, h43, h61, h68⟩
  have h70 : SS A C K G := ⟨F, M, m, h50, h55, h40, h43, h61, h68⟩
  have h71 : SS C A K G := («lemma:samesidesymmetric» A C K G h70).1
  have h72 : BE D K C := «axiom:betweennesssymmetry» C K D h6
  have h73 : BE B G A := «axiom:betweennesssymmetry» A G B h4
  have h74 : BE H K G := h19
  have h75 : EA H K C K G A := h35
  have h76 : PR D C B A := «proposition:28A» D K C B G A H h72 h73 h74 h75 h71
  have h77 : PR C D A B := («lemma:parallelflip» D C B A h76).2.2
  have h78 : PR A B C D := «lemma:parallelsymmetric» C D A B h77
  exact h78

end Euclid
