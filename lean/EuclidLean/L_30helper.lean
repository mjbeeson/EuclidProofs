import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearbetween
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_crisscross
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:30helper» (A B E F G H : 𝕄) (h1 : PR A B E F) (h2 : BE A G B) (h3 : BE E H F) (h4 : ¬(CR A F G H)) :
    CR A E G H := by
  have h5 : CO A G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  have h6 : CO E H F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h7 : CO B A G := («lemma:collinearorder» A G B h5).2.2.1
  have h8 : CO E F H := («lemma:collinearorder» E H F h6).2.2.2.1
  have h9 : NE H F := («lemma:betweennotequal» E H F h3).1
  have h10 : NE E H := («lemma:betweennotequal» E H F h3).2.1
  have h11 : NE H E := «lemma:inequalitysymmetric» E H h10
  have h12 : NE F H := «lemma:inequalitysymmetric» H F h9
  have h13 : NE A G := («lemma:betweennotequal» A G B h2).2.1
  have h14 : NE G A := «lemma:inequalitysymmetric» A G h13
  have h15 : PR A B F E := («lemma:parallelflip» A B E F h1).2.1
  have h16 : CO F E H := («lemma:collinearorder» E F H h8).1
  have h17 : PR A B H E := «lemma:collinearparallel» A B F E H h15 h16 h11
  have h18 : PR A B H F := «lemma:collinearparallel» A B E F H h1 h8 h9
  have h19 : PR H F A B := «lemma:parallelsymmetric» A B H F h18
  have h20 : PR H F B A := («lemma:parallelflip» H F A B h19).2.1
  have h21 : PR H F G A := «lemma:collinearparallel» H F B A G h20 h7 h14
  have h22 : PR H F A G := («lemma:parallelflip» H F G A h21).2.1
  have h23 : PR A G H F := «lemma:parallelsymmetric» H F A G h22
  have h24 : PR A G F H := («lemma:parallelflip» A G H F h23).2.1
  have h25 : CR A H F G := «lemma:crisscross» A G F H h24 h4
  obtain ⟨M, h26⟩ := id h25
  have h27 : BE A M H := h26.1
  have h28 : NC A E F := («lemma:parallelNC» A B E F h1).2.1
  have h29 : NC F E A := («lemma:NCorder» A E F h28).2.2.2.2
  have h30 : BE F H E := «axiom:betweennesssymmetry» E H F h3
  obtain ⟨p, h31⟩ := «postulate:Pasch-outer» A M H F E h27 h30 h29
  have h32 : BE A p E := h31.1
  have h33 : BE F M p := h31.2
  have h34 : BE F M G := h26.2
  have h35 : CO F M G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h34))))
  have h36 : CO F M p := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h33))))
  have h37 : NE F M := («lemma:betweennotequal» F M G h34).2.1
  have h38 : CO M G p := «lemma:collinear4» F M G p h35 h36 h37
  have h39 : CO M p G := («lemma:collinearorder» M G p h38).2.2.2.1
  have h40 : CO M p F := («lemma:collinearorder» F M p h36).2.1
  have h41 : NE M p := («lemma:betweennotequal» F M p h33).1
  have h42 : CO p G F := «lemma:collinear4» M p G F h39 h40 h41
  have h43 : CO G F p := («lemma:collinearorder» p G F h42).2.1
  have h44 : CO A G B := h5
  have h45 : CO H F E := («lemma:collinearorder» E H F h6).2.1
  have h46 : NE A B := («lemma:betweennotequal» A G B h2).2.2
  have h47 : NE A G := («lemma:betweennotequal» A G B h2).2.1
  have h48 : NE E F := («lemma:betweennotequal» E H F h3).2.2
  have h49 : NE F E := «lemma:inequalitysymmetric» E F h48
  have h50 : PR A B H E := h17
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h51'⟩ := id h50
  have h51 : ¬(ME A B H E) := h51'.2.2.2.2.2.2.2.2.1
  have h52 : BE G p F := «lemma:collinearbetween» A G B H F E p h44 h45 h46 h11 h47 h49 h51 h32 h43
  have h53 : BE F M p := h31.2
  have h54 : BE F p G := «axiom:betweennesssymmetry» G p F h52
  have h55 : BE M p G := «lemma:3.6a» F M p G h53 h54
  have h56 : BE G p M := «axiom:betweennesssymmetry» M p G h55
  have h57 : NC A G H := («lemma:parallelNC» A G H F h23).1
  have h58 : NC A H G := («lemma:NCorder» A G H h57).2.2.2.1
  obtain ⟨m, h59⟩ := «postulate:Pasch-outer» G p M A H h56 h27 h58
  have h60 : BE G m H := h59.1
  have h61 : BE A p m := h59.2
  have h62 : CO A p m := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h61))))
  have h63 : CO A p E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h32))))
  have h64 : NE A p := («lemma:betweennotequal» A p m h61).2.1
  have h65 : CO p m E := «lemma:collinear4» A p m E h62 h63 h64
  have h66 : CO p m A := («lemma:collinearorder» A p m h62).2.1
  have h67 : NE p m := («lemma:betweennotequal» A p m h61).1
  have h68 : CO m E A := «lemma:collinear4» p m E A h65 h66 h67
  have h69 : CO A E m := («lemma:collinearorder» m E A h68).2.2.2.2
  have h70 : PR H F A G := h22
  have h71 : CO A G B := h5
  have h72 : NE G B := («lemma:betweennotequal» A G B h2).1
  have h73 : NE B G := «lemma:inequalitysymmetric» G B h72
  have h74 : PR H F B G := «lemma:collinearparallel» H F A G B h70 h71 h73
  have h75 : PR B G H F := «lemma:parallelsymmetric» H F B G h74
  have h76 : PR G B F H := («lemma:parallelflip» B G H F h75).2.2
  obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h77'⟩ := id h76
  have h77 : ¬(ME G B F H) := h77'.2.2.2.2.2.2.2.2.1
  have h78 : CO G A B := («lemma:collinearorder» A G B h71).1
  have h79 : CO F E H := h16
  have h80 : NE F H := h12
  have h81 : NE G A := h14
  have h82 : NE E H := h10
  have h83 : BE A m E := «lemma:collinearbetween» G A B F E H m h78 h79 h72 h80 h81 h82 h77 h60 h69
  have h84 : CR A E G H := ⟨m, h83, h60⟩
  exact h84

end Euclid
