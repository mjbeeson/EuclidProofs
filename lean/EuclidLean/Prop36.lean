import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel2
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_crisscross
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.Prop33
import EuclidLean.Prop34
import EuclidLean.Prop35

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:36» (A B C D E F G H : 𝕄) (h1 : PG A B C D) (h2 : PG E F G H) (h3 : CO A D E) (h4 : CO A D H) (h5 : CO B C F) (h6 : CO B C G) (h7 : EE B C F G) :
    EF A B C D E F G H := by
  have h8 : (PR A B C D) ∧ (PR A D B C) := h1
  have h9 : (PR E F G H) ∧ (PR E H F G) := h2
  have h10 : PR A B C D := h8.1
  have h11 : PR E F G H := h9.1
  have h12 : PR E H F G := h9.2
  have h13 : NC E H G := («lemma:parallelNC» E H F G h12).2.2.2
  have h14 : NE E H := («lemma:NCdistinct» E H G h13).1
  have h15 : NC A B C := («lemma:parallelNC» A B C D h10).1
  have h16 : NE B C := («lemma:NCdistinct» A B C h15).2.1
  have h17 : EE E H F G := («proposition:34» E F G H h2).1
  have h18 : EE F G E H := «lemma:congruencesymmetric» E H F G h17
  have h19 : EE B C E H := «lemma:congruencetransitive» B C F G E H h7 h18
  have h20 : PR A D B C := h8.2
  have h21 : PR B C A D := «lemma:parallelsymmetric» A D B C h20
  have h22 : PR B C E H := «lemma:collinearparallel2» B C A D E H h21 h3 h4 h14
  have h23 : PR E H B C := «lemma:parallelsymmetric» B C E H h22
  have h24 : EE E H B C := «lemma:congruencesymmetric» B C E H h19
  have h30 : (CR E C B H) ∨ (CR E B H C) := by
    have hf : (¬((CR E C B H) ∨ (CR E B H C))) → False := by
      intro h25
      have h26 : (¬(CR E C B H)) ∧ (¬(CR E B H C)) := ⟨fun h => h25 (Or.inl h), fun h => h25 (Or.inr (h))⟩
      have h27 : ¬(CR E C B H) := h26.1
      have h28 : ¬(CR E B H C) := h26.2
      have h29 : CR E C B H := «lemma:crisscross» E H B C h23 h28
      exact h27 h29
    exact Classical.byContradiction hf
  have h110 : EF A B C D E F G H := by
    rcases h30 with h32 | h72
    · obtain ⟨M, h33⟩ := id h32
      have h34 : BE E M C := h33.1
      have h35 : BE B M H := h33.2
      have h36 : BE H M B := «axiom:betweennesssymmetry» B M H h35
      have h37 : (PR E B H C) ∧ (EE E B H C) := «proposition:33» E H B C M h23 h24 h34 h36
      have h38 : PR E B H C := h37.1
      have h39 : PR E B C H := («lemma:parallelflip» E B H C h38).2.1
      have h40 : PG E B C H := ⟨h39, h23⟩
      have h41 : EF A B C D E B C H := «proposition:35» A B C D E H h1 h40 h3 h4
      have h42 : CO B C F := h5
      have h43 : CO B C G := h6
      have h44 : NE B C := h16
      have h45 : CO C F G := «lemma:collinear4» B C F G h42 h43 h44
      have h46 : CO G F C := («lemma:collinearorder» C F G h45).2.2.2.2
      have h47 : CO C B F := («lemma:collinearorder» B C F h42).1
      have h48 : CO C B G := («lemma:collinearorder» B C G h43).1
      have h49 : NE C B := «lemma:inequalitysymmetric» B C h44
      have h50 : CO B F G := «lemma:collinear4» C B F G h47 h48 h49
      have h51 : CO G F B := («lemma:collinearorder» B F G h50).2.2.2.2
      have h52 : PR E H F G := h9.2
      have h53 : PR F G E H := «lemma:parallelsymmetric» E H F G h52
      have h54 : PR G F H E := («lemma:parallelflip» F G E H h53).2.2
      have h55 : PR E F G H := h2.1
      have h56 : PR G H E F := «lemma:parallelsymmetric» E F G H h55
      have h57 : (PR G H E F) ∧ (PR G F H E) := ⟨h56, h54⟩
      have h58 : PG G H E F := ⟨h56, h54⟩
      have h59 : PR E B C H := h39
      have h60 : PR C H E B := «lemma:parallelsymmetric» E B C H h59
      have h61 : PR E H B C := h23
      have h62 : PR B C E H := «lemma:parallelsymmetric» E H B C h61
      have h63 : PR C B H E := («lemma:parallelflip» B C E H h62).2.2
      have h64 : (PR C H E B) ∧ (PR C B H E) := ⟨h60, h63⟩
      have h65 : PG C H E B := ⟨h60, h63⟩
      have h66 : EF G H E F C H E B := «proposition:35» G H E F C B h58 h65 h46 h51
      have h67 : EF G H E F E B C H := («axiom:EFpermutation» G H E F C H E B h66).2.2.1
      have h68 : EF E B C H G H E F := «axiom:EFsymmetric» G H E F E B C H h67
      have h69 : EF A B C D G H E F := «axiom:EFtransitive» A B C D E B C H G H E F h41 h68
      have h70 : EF A B C D E F G H := («axiom:EFpermutation» A B C D G H E F h69).2.2.1
      exact h70
    · obtain ⟨M, h73⟩ := id h72
      have h74 : BE E M B := h73.1
      have h75 : BE H M C := h73.2
      have h76 : PR H E B C := («lemma:parallelflip» E H B C h23).1
      have h77 : EE H E B C := («lemma:congruenceflip» E H B C h24).2.1
      have h78 : (PR H B E C) ∧ (EE H B E C) := «proposition:33» H E B C M h76 h77 h75 h74
      have h79 : PR H B E C := h78.1
      have h80 : PR H B C E := («lemma:parallelflip» H B E C h79).2.1
      have h81 : PG H B C E := ⟨h80, h76⟩
      have h82 : EF A B C D H B C E := «proposition:35» A B C D H E h1 h81 h4 h3
      have h83 : CO B C F := h5
      have h84 : CO B C G := h6
      have h85 : NE B C := h16
      have h86 : CO C G F := «lemma:collinear4» B C G F h84 h83 h85
      have h87 : CO F G C := («lemma:collinearorder» C G F h86).2.2.2.2
      have h88 : CO C B G := («lemma:collinearorder» B C G h84).1
      have h89 : CO C B F := («lemma:collinearorder» B C F h83).1
      have h90 : NE C B := «lemma:inequalitysymmetric» B C h85
      have h91 : CO B G F := «lemma:collinear4» C B G F h88 h89 h90
      have h92 : CO F G B := («lemma:collinearorder» B G F h91).2.2.2.2
      have h93 : PR H E F G := («lemma:parallelflip» E H F G h12).1
      have h94 : PR F G H E := «lemma:parallelsymmetric» H E F G h93
      have h95 : PR F G E H := («lemma:parallelflip» F G H E h94).2.1
      have h96 : PR F E H G := («lemma:parallelflip» E F G H h11).2.2
      have h97 : (PR F E H G) ∧ (PR F G E H) := ⟨h96, h95⟩
      have h98 : PG F E H G := ⟨h96, h95⟩
      have h99 : PR H B C E := h80
      have h100 : PR C E H B := «lemma:parallelsymmetric» H B C E h99
      have h101 : PR C B E H := («lemma:parallelflip» B C E H h22).1
      have h102 : (PR C E H B) ∧ (PR C B E H) := ⟨h100, h101⟩
      have h103 : PG C E H B := ⟨h100, h101⟩
      have h104 : EF F E H G C E H B := «proposition:35» F E H G C B h98 h103 h87 h92
      have h105 : EF F E H G H B C E := («axiom:EFpermutation» F E H G C E H B h104).2.2.1
      have h106 : EF H B C E F E H G := «axiom:EFsymmetric» F E H G H B C E h105
      have h107 : EF A B C D F E H G := «axiom:EFtransitive» A B C D H B C E F E H G h82 h106
      have h108 : EF A B C D E F G H := («axiom:EFpermutation» A B C D F E H G h107).2.2.2.1
      exact h108
  exact h110

end Euclid
