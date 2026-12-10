import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_PGrectangle
import EuclidAuto.L_collinearparallel2
import EuclidAuto.L_collinearright
import EuclidAuto.L_differenceofparts
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_ray4
import EuclidAuto.L_rectangleparallelogram
import EuclidAuto.L_sameside2
import EuclidAuto.Prop33B
import EuclidAuto.Prop34
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rectanglecut» (A B C D E : 𝕄) (h1 : RE A B C D) (h2 : BE A E B) :
    ∃ X, (BE D X C) ∧ (RE A E X D) ∧ (RE E B C X) ∧ (EE D X A E) := by
  have h3 : (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) ∧ (CR A C B D) := h1
  have h6 : PG A B C D := «lemma:rectangleparallelogram» A B C D h1
  have h7 : (EE A D B C) ∧ (EE A B D C) ∧ (EA B A D D C B) ∧ (EA A D C C B A) ∧ (TC B A D D C B) := «proposition:34» A B C D h6
  have h10 : LT A E A B := ⟨E, h2, (show EE A E A E by bk)⟩
  have h11 : LT A E D C := «lemma:lessthancongruence» A E A B D C h10 (by bk)
  obtain ⟨X, h12⟩ := id h11
  have h15 : PR A B C D := h6.1
  have h16 : PR A D B C := h6.2
  have h17 : TP A D B C := «lemma:paralleldef2B» A D B C h16
  have h18 : (NE A D) ∧ (NE B C) ∧ (¬(ME A D B C)) ∧ (SS B C A D) := h17
  have h22 : CO A A D := Or.inl (show A = A by bk)
  have h25 : RA A B E := «lemma:ray4» A E B (Or.inl h2) (by bk)
  have h26 : SS C E A D := «lemma:sameside2» C B A D A E (by bk) h22 h25
  have h29 : CO A D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h32 : RA D C X := «lemma:ray4» D X C (Or.inl (show BE D X C by bk)) (by bk)
  have h33 : SS E X A D := «lemma:sameside2» E C A D D X (by bk) h29 h32
  have h34 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h2)))))
  have h35 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h37 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h38 : CO D X C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D X C by bk)))))
  have h40 : CO C D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h42 : CO C D C := Or.inr (Or.inl (show C = C by bk))
  have h49 : PR A B X D := «lemma:collinearparallel2» A B C D X D h15 (by bk) h40 (by bk)
  have h51 : PR X D E A := «lemma:collinearparallel2» X D A B E A (by bk) h34 h35 (by bk)
  have h55 : (PR E X A D) ∧ (EE E X A D) := «proposition:33B» E A X D (by bk) (by bk) h33
  have h57 : PR X D A E := «lemma:collinearparallel2» X D A B A E (by bk) h35 h34 (by bk)
  have h60 : PG A E X D := ⟨(show PR A E X D by bk), (show PR A D E X by bk)⟩
  have h61 : RR D A E := «lemma:8.3» D A B E (by bk) h25
  have h62 : RE A E X D := «lemma:PGrectangle» A E X D h60 h61
  have h63 : PR A B X C := «lemma:collinearparallel2» A B C D X C h15 (by bk) h42 (by bk)
  have h65 : PR X C E B := «lemma:collinearparallel2» X C A B E B (by bk) h34 h37 (by bk)
  have h67 : EE E B X C := «lemma:differenceofparts» A E D X B C (by bk) (by bk) h2 (by bk)
  have h69 : TP B C A D := «lemma:paralleldef2B» B C A D (by bk)
  have h70 : (NE B C) ∧ (NE A D) ∧ (¬(ME B C A D)) ∧ (SS A D B C) := h69
  have h73 : CO B B C := Or.inl (show B = B by bk)
  have h77 : RA B A E := «lemma:ray4» B E A (Or.inl (show BE B E A by bk)) (by bk)
  have h78 : SS D E B C := «lemma:sameside2» D A B C B E (by bk) h73 h77
  have h80 : CO B C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h84 : RA C D X := «lemma:ray4» C X D (Or.inl (show BE C X D by bk)) (by bk)
  have h85 : SS E X B C := «lemma:sameside2» E D B C C X (by bk) h80 h84
  have h86 : (PR E X B C) ∧ (EE E X B C) := «proposition:33B» E B X C (by bk) h67 h85
  have h89 : PG E B C X := ⟨(show PR E B C X by bk), (show PR E X B C by bk)⟩
  have h90 : (RR D A E) ∧ (RR A E X) ∧ (RR E X D) ∧ (RR X D A) ∧ (CR A X E D) := h62
  have h94 : RR B E X := «lemma:collinearright» A E X B (by bk) (by bk) (by bk)
  have h95 : RR X E B := «lemma:8.2» B E X h94
  have h96 : RE E B C X := «lemma:PGrectangle» E B C X h89 h95
  exact ⟨X, (show (BE D X C) ∧ (RE A E X D) ∧ (RE E B C X) ∧ (EE D X A E) by bk)⟩

end Euclid
