import EuclidAuto.Basic
import EuclidAuto.L_PGsymmetric
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearparallel2
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_parallelNC
import EuclidAuto.Prop33
import EuclidAuto.Prop34
import EuclidAuto.Prop35
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:36A» (A B C D E F G H M : 𝕄) (h1 : PG A B C D) (h2 : PG E F G H) (h3 : CO A D E) (h4 : CO A D H) (h5 : CO B C F) (h6 : CO B C G) (h7 : EE B C F G) (h8 : BE B M H) (h9 : BE C M E) :
    EF A B C D E F G H := by
  have h10 : (PR A B C D) ∧ (PR A D B C) := h1
  have h12 : EE E H F G := («proposition:34» E F G H h2).1
  have h14 : EE B C E H := «lemma:congruencetransitive» B C F G E H h7 (by bk)
  have h19 : NC A B C := («lemma:parallelNC» A B C D (by bk)).1
  have h21 : NE E H := «axiom:nocollapse» B C E H (by bk) h14
  have h22 : PR B C E H := «lemma:collinearparallel2» B C A D E H (by bk) (by bk) (by bk) h21
  have h25 : (PR B E C H) ∧ (EE B E C H) := «proposition:33» B C E H M h22 h14 (by bk) (by bk)
  have h29 : PG E B C H := ⟨(show PR E B C H by bk), (show PR E H B C by bk)⟩
  have h30 : EF A B C D E B C H := «proposition:35» A B C D E H h1 h29 (by bk) (by bk)
  have h31 : PG C H E B := «lemma:PGsymmetric» E B C H h29
  have h32 : NC A B C := («lemma:parallelNC» A B C D (by bk)).1
  have h37 : CO C F G := «lemma:collinear4» B C F G (by bk) (by bk) (by bk)
  have h41 : CO B F G := «lemma:collinear4» C B F G (by bk) (by bk) (by bk)
  have h43 : PG G H E F := «lemma:PGsymmetric» E F G H h2
  have h44 : EF G H E F C H E B := «proposition:35» G H E F C B h43 h31 (by bk) (by bk)
  have h45 : EF G H E F E B C H := («axiom:EFpermutation» G H E F C H E B h44).2.2.1
  have h46 : EF E B C H G H E F := «axiom:EFsymmetric» G H E F E B C H h45
  have h47 : EF A B C D G H E F := «axiom:EFtransitive» A B C D E B C H G H E F h30 h46
  have h48 : EF A B C D E F G H := («axiom:EFpermutation» A B C D G H E F h47).2.2.1
  exact h48

end Euclid
