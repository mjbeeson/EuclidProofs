import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_PGsymmetric
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel2
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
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

theorem «proposition:36A» (A B C D E F G H M : 𝕄) (h1 : PG A B C D) (h2 : PG E F G H) (h3 : CO A D E) (h4 : CO A D H) (h5 : CO B C F) (h6 : CO B C G) (h7 : EE B C F G) (h8 : BE B M H) (h9 : BE C M E) :
    EF A B C D E F G H := by
  have h10 : (PR A B C D) ∧ (PR A D B C) := h1
  have h11 : PR A B C D := h10.1
  have h12 : EE E H F G := («proposition:34» E F G H h2).1
  have h13 : EE F G E H := «lemma:congruencesymmetric» E H F G h12
  have h14 : EE B C E H := «lemma:congruencetransitive» B C F G E H h7 h13
  have h15 : PR A D B C := h10.2
  have h16 : PR B C A D := «lemma:parallelsymmetric» A D B C h15
  have h17 : CO A D E := h3
  have h18 : CO A D H := h4
  have h19 : NC A B C := («lemma:parallelNC» A B C D h11).1
  have h20 : NE B C := («lemma:NCdistinct» A B C h19).2.1
  have h21 : NE E H := «axiom:nocollapse» B C E H h20 h14
  have h22 : PR B C E H := «lemma:collinearparallel2» B C A D E H h16 h17 h18 h21
  have h23 : BE B M H := h8
  have h24 : BE C M E := h9
  have h25 : (PR B E C H) ∧ (EE B E C H) := «proposition:33» B C E H M h22 h14 h23 h24
  have h26 : PR B E C H := h25.1
  have h27 : PR E B C H := («lemma:parallelflip» B E C H h26).1
  have h28 : PR E H B C := «lemma:parallelsymmetric» B C E H h22
  have h29 : PG E B C H := ⟨h27, h28⟩
  have h30 : EF A B C D E B C H := «proposition:35» A B C D E H h1 h29 h17 h18
  have h31 : PG C H E B := «lemma:PGsymmetric» E B C H h29
  have h32 : NC A B C := («lemma:parallelNC» A B C D h11).1
  have h33 : NE B C := («lemma:NCdistinct» A B C h32).2.1
  have h34 : NE C B := «lemma:inequalitysymmetric» B C h33
  have h35 : CO B C F := h5
  have h36 : CO B C G := h6
  have h37 : CO C F G := «lemma:collinear4» B C F G h35 h36 h33
  have h38 : CO G F C := («lemma:collinearorder» C F G h37).2.2.2.2
  have h39 : CO C B F := («lemma:collinearorder» B C F h35).1
  have h40 : CO C B G := («lemma:collinearorder» B C G h36).1
  have h41 : CO B F G := «lemma:collinear4» C B F G h39 h40 h34
  have h42 : CO G F B := («lemma:collinearorder» B F G h41).2.2.2.2
  have h43 : PG G H E F := «lemma:PGsymmetric» E F G H h2
  have h44 : EF G H E F C H E B := «proposition:35» G H E F C B h43 h31 h38 h42
  have h45 : EF G H E F E B C H := («axiom:EFpermutation» G H E F C H E B h44).2.2.1
  have h46 : EF E B C H G H E F := «axiom:EFsymmetric» G H E F E B C H h45
  have h47 : EF A B C D G H E F := «axiom:EFtransitive» A B C D E B C H G H E F h30 h46
  have h48 : EF A B C D E F G H := («axiom:EFpermutation» A B C D G H E F h47).2.2.1
  exact h48

end Euclid
