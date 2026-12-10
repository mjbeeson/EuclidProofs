import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_Euclid4
import EuclidAuto.L_III_31A
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_collinearright
import EuclidAuto.L_radiiequal
import EuclidAuto.L_rightangleNC
import EuclidAuto.Prop04
import EuclidAuto.Prop11
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.6» (J E P Q A : 𝕄) (h1 : CI J E P Q) (h2 : ON A J) :
    ∃ B C D, (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (SQ A B C D) := by
  have h3 : NE E A := «lemma:centernotoncircle» J E P Q A h1 h2
  have h5 : EE E A P Q := «axiom:circle-center-radius» J E P Q A h1 h2
  have h6 : NE P Q := «axiom:nocollapse» E A P Q h3 h5
  have h9 : IC E J := ⟨E, P, Q, h1, Or.inl (show E = E by bk)⟩
  obtain ⟨a, C, h10⟩ := «postulate:line-circle» J E P Q E A h1 h9 (by bk)
  obtain ⟨t, h13⟩ := «proposition:11» A E C (by bk)
  have h14 : NC A E t := «lemma:rightangleNC» A E t h13
  obtain ⟨B, D, h17⟩ := «postulate:line-circle» J E P Q E t h1 h9 (by bk)
  have h23 : EE E B P Q := «axiom:circle-center-radius» J E P Q B h1 (by bk)
  have h24 : NE E B := «lemma:centernotoncircle» J E P Q B h1 (by bk)
  have h26 : RR t E A := «lemma:8.2» A E t h13
  have h27 : RR B E A := «lemma:collinearright» t E A B h26 (by bk) (by bk)
  have h28 : RR A E B := «lemma:8.2» B E A h27
  have h29 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E C by bk)))))
  have h32 : RR C E B := «lemma:collinearright» A E B C h28 h29 (by bk)
  have h33 : RR B E C := «lemma:8.2» C E B h32
  have h34 : CO B E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B E D by bk)))))
  have h37 : RR D E C := «lemma:collinearright» B E C D h33 h34 (by bk)
  have h38 : RR C E D := «lemma:8.2» D E C h37
  have h39 : RR D E A := «lemma:collinearright» B E A D h27 h34 (by bk)
  have h40 : EE E A E B := «lemma:radiiequal» J E P Q A B h1 h2 (by bk)
  have h41 : EE E B E C := «lemma:radiiequal» J E P Q B C h1 (by bk) (by bk)
  have h42 : EE E C E D := «lemma:radiiequal» J E P Q C D h1 (by bk) (by bk)
  have h43 : EE E D E A := «lemma:radiiequal» J E P Q D A h1 (by bk) h2
  have h44 : EE E A E C := «lemma:radiiequal» J E P Q A C h1 h2 (by bk)
  have h45 : EE E B E D := «lemma:radiiequal» J E P Q B D h1 (by bk) (by bk)
  have h46 : EA A E B B E C := «lemma:Euclid4» A E B B E C h28 h33
  have h47 : EE A B B C := («proposition:04» E A E B B C h40 h41 h46).1
  have h48 : EA A E B C E D := «lemma:Euclid4» A E B C E D h28 h38
  have h49 : EE A B C D := («proposition:04» E A E C B D h44 h45 h48).1
  have h50 : EA A E B D E A := «lemma:Euclid4» A E B D E A h28 h39
  have h51 : EE E A E D := «lemma:radiiequal» J E P Q A D h1 h2 (by bk)
  have h52 : EE E B E A := «lemma:radiiequal» J E P Q B A h1 (by bk) h2
  have h53 : EE A B D A := («proposition:04» E A E D B A h51 h52 h50).1
  have h54 : NC A E B := «lemma:rightangleNC» A E B h28
  have h57 : NC D E A := «lemma:rightangleNC» D E A h39
  have h60 : RR B A D := «lemma:III.31A» J E P Q A B D h1 h2 (by bk) (by bk) (by bk) (by bk) (by bk)
  have h61 : RR D A B := «lemma:8.2» B A D h60
  have h62 : NC B E C := «lemma:rightangleNC» B E C h33
  have h64 : RR A B C := «lemma:III.31A» J E P Q B A C h1 (by bk) h2 (by bk) (by bk) (by bk) (by bk)
  have h65 : NC C E D := «lemma:rightangleNC» C E D h38
  have h68 : RR B C D := «lemma:III.31A» J E P Q C B D h1 (by bk) (by bk) (by bk) (by bk) (by bk) (by bk)
  have h71 : RR C D A := «lemma:III.31A» J E P Q D C A h1 (by bk) (by bk) h2 (by bk) (by bk) (by bk)
  have h72 : SQ A B C D := ⟨h49, h47, h53, h61, h64, h68, h71⟩
  exact ⟨B, C, D, (show (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (SQ A B C D) by bk)⟩

end Euclid
