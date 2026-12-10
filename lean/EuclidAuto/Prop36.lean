import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearparallel2
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_crisscross
import EuclidAuto.L_parallelNC
import EuclidAuto.Prop33
import EuclidAuto.Prop34
import EuclidAuto.Prop35
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:36» (A B C D E F G H : 𝕄) (h1 : PG A B C D) (h2 : PG E F G H) (h3 : CO A D E) (h4 : CO A D H) (h5 : CO B C F) (h6 : CO B C G) (h7 : EE B C F G) :
    EF A B C D E F G H := by
  have h8 : (PR A B C D) ∧ (PR A D B C) := h1
  have h9 : (PR E F G H) ∧ (PR E H F G) := h2
  have h13 : NC E H G := («lemma:parallelNC» E H F G (by bk)).2.2.2
  have h15 : NC A B C := («lemma:parallelNC» A B C D (by bk)).1
  have h17 : EE E H F G := («proposition:34» E F G H h2).1
  have h19 : EE B C E H := «lemma:congruencetransitive» B C F G E H h7 (by bk)
  have h22 : PR B C E H := «lemma:collinearparallel2» B C A D E H (by bk) h3 h4 (by bk)
  have h30 : (CR E C B H) ∨ (CR E B H C) := by
    have hf : (¬((CR E C B H) ∨ (CR E B H C))) → False := by
      intro h25
      have h26 : (¬(CR E C B H)) ∧ (¬(CR E B H C)) := ⟨fun h => h25 (Or.inl h), fun h => h25 (Or.inr (h))⟩
      have h29 : CR E C B H := «lemma:crisscross» E H B C (by bk) (by bk)
      exact (show ¬(CR E C B H) by bk) h29
    exact Classical.byContradiction hf
  have h110 : EF A B C D E F G H := by
    rcases h30 with h32 | h72
    · obtain ⟨M, h33⟩ := id h32
      have h37 : (PR E B H C) ∧ (EE E B H C) := «proposition:33» E H B C M (by bk) (by bk) (by bk) (by bk)
      have h40 : PG E B C H := ⟨(show PR E B C H by bk), (show PR E H B C by bk)⟩
      have h41 : EF A B C D E B C H := «proposition:35» A B C D E H h1 h40 h3 h4
      have h45 : CO C F G := «lemma:collinear4» B C F G (by bk) (by bk) (by bk)
      have h50 : CO B F G := «lemma:collinear4» C B F G (by bk) (by bk) (by bk)
      have h55 : PR E F G H := h2.1
      have h58 : PG G H E F := ⟨(show PR G H E F by bk), (show PR G F H E by bk)⟩
      have h65 : PG C H E B := ⟨(show PR C H E B by bk), (show PR C B H E by bk)⟩
      have h66 : EF G H E F C H E B := «proposition:35» G H E F C B h58 h65 (by bk) (by bk)
      have h67 : EF G H E F E B C H := («axiom:EFpermutation» G H E F C H E B h66).2.2.1
      have h68 : EF E B C H G H E F := «axiom:EFsymmetric» G H E F E B C H h67
      have h69 : EF A B C D G H E F := «axiom:EFtransitive» A B C D E B C H G H E F h41 h68
      have h70 : EF A B C D E F G H := («axiom:EFpermutation» A B C D G H E F h69).2.2.1
      exact h70
    · obtain ⟨M, h73⟩ := id h72
      have h78 : (PR H B E C) ∧ (EE H B E C) := «proposition:33» H E B C M (by bk) (by bk) (by bk) (by bk)
      have h81 : PG H B C E := ⟨(show PR H B C E by bk), (show PR H E B C by bk)⟩
      have h82 : EF A B C D H B C E := «proposition:35» A B C D H E h1 h81 h4 h3
      have h86 : CO C G F := «lemma:collinear4» B C G F (by bk) (by bk) (by bk)
      have h91 : CO B G F := «lemma:collinear4» C B G F (by bk) (by bk) (by bk)
      have h98 : PG F E H G := ⟨(show PR F E H G by bk), (show PR F G E H by bk)⟩
      have h103 : PG C E H B := ⟨(show PR C E H B by bk), (show PR C B E H by bk)⟩
      have h104 : EF F E H G C E H B := «proposition:35» F E H G C B h98 h103 (by bk) (by bk)
      have h105 : EF F E H G H B C E := («axiom:EFpermutation» F E H G C E H B h104).2.2.1
      have h106 : EF H B C E F E H G := «axiom:EFsymmetric» F E H G H B C E h105
      have h107 : EF A B C D F E H G := «axiom:EFtransitive» A B C D H B C E F E H G h82 h106
      have h108 : EF A B C D E F G H := («axiom:EFpermutation» A B C D F E H G h107).2.2.2.1
      exact h108
  exact h110

end Euclid
