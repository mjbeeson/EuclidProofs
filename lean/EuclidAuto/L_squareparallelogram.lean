import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_Euclid4
import EuclidAuto.L_NChelper
import EuclidAuto.L_betweennesspreserved
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_diagonalsbisect
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_extension
import EuclidAuto.L_layoffunique
import EuclidAuto.L_oppositesideflip
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_righttogether
import EuclidAuto.Prop04
import EuclidAuto.Prop46
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:squareparallelogram» (A B C D : 𝕄) (h1 : SQ A B C D) :
    PG A B C D := by
  have h2 : (EE A B C D) ∧ (EE A B B C) ∧ (EE A B D A) ∧ (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) := h1
  have h6 : NC D A B := «lemma:rightangleNC» D A B (by bk)
  obtain ⟨R, h8⟩ := «lemma:extension» D A D A (by bk) (by bk)
  have h12 : CO D A R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D A R by bk)))))
  have h14 : CO D A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h16 : NC R A B := «lemma:NChelper» D A B R A h6 h12 h14 (by bk)
  obtain ⟨c, E, h18⟩ := «proposition:46» A B R (by bk) (by bk)
  have h22 : (EE A B c E) ∧ (EE A B B c) ∧ (EE A B E A) ∧ (RR E A B) ∧ (RR A B c) ∧ (RR B c E) ∧ (RR c E A) := (show SQ A B c E by bk)
  have h26 : CO R A D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE R A D by bk)))))
  have h28 : RR R A B := «lemma:collinearright» D A B R (by bk) (by bk) (by bk)
  have h29 : RR B A R := «lemma:8.2» R A B h28
  have h30 : OS E B A R := «lemma:oppositesideflip» E A B R (by bk)
  have h31 : BE E A R := («lemma:righttogether» E A B R (by bk) h29 h30).2
  have h33 : RA A D E := ⟨R, (show BE R A E by bk), (show BE R A D by bk)⟩
  have h34 : EE A B E A := (show SQ A B c E by bk).2.2.1
  have h36 : EE E A D A := «lemma:congruencetransitive» E A A B D A (by bk) (by bk)
  have h40 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h41 : E = D := «lemma:layoffunique» A D E D h33 h40 (by bk)
  have h42 : PG A B c D := by have hr := (show PG A B c E by bk); subst h41; exact hr
  have h43 : EE A B C D := h1.1
  have h44 : SQ A B c D := by have hr := (show SQ A B c E by bk); subst h41; exact hr
  have h45 : EE A B c D := h44.1
  have h47 : EE c D C D := «lemma:congruencetransitive» c D A B C D (by bk) h43
  have h48 : EE A B B C := h1.2.1
  have h49 : EE A B B c := h44.2.1
  have h51 : EE B c B C := «lemma:congruencetransitive» B c A B B C (by bk) h48
  have h53 : RR B C D := h1.2.2.2.2.2.1
  have h54 : RR B c D := h44.2.2.2.2.2.1
  have h55 : EA B c D B C D := «lemma:Euclid4» B c D B C D h54 h53
  have h56 : (EE B D B D) ∧ (EA c B D C B D) ∧ (EA c D B C D B) := «proposition:04» c B C B D D (by bk) h47 h55
  obtain ⟨m, h58⟩ := «lemma:diagonalsbisect» A B c D h42
  have h61 : (BE A m c) ∧ (EE A m m c) := (show MI A m c by bk)
  have h62 : (BE B m D) ∧ (EE B m m D) := (show MI B m D by bk)
  have h69 : NC C D A := «lemma:rightangleNC» C D A (by bk)
  have h70 : RR c D A := by have hr := (show RR c E A by bk); subst h41; exact hr
  have h71 : NC c D A := «lemma:rightangleNC» c D A h70
  have h74 : CO A c c := Or.inr (Or.inr (Or.inl (show c = c by bk)))
  have h75 : CO A m c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A m c by bk)))))
  have h78 : NC m c D := «lemma:NChelper» A c D m c (by bk) (by bk) h74 (by bk)
  have h88 : NC C D m := by
    have hf : (CO C D m) → False := by
      intro h80
      have h81 : CO B m D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B m D by bk)))))
      have h85 : CO D B C := «lemma:collinear4» m D B C (by bk) (by bk) (by bk)
      have h87 : NC B C D := «lemma:rightangleNC» B C D h53
      exact nc_co_false h87 (show CO B C D by bk)
    exact nc_of_not_co hf
  have h93 : RA D B m := «lemma:ray4» D m B (Or.inl (show BE D m B by bk)) (by bk)
  have h96 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h97 : EA c D B C D m := «lemma:equalangleshelper» c D B C D B C m (by bk) h96 h93
  have h101 : RA D c c := «lemma:ray4» D c c (Or.inr (Or.inl (show c = c by bk))) (by bk)
  have h102 : EA C D m c D m := «lemma:equalangleshelper» C D m c D B c m (by bk) h101 h93
  have h104 : EE c m C m := («proposition:04» D c D C m m (by bk) (by bk) (by bk)).1
  have h108 : RR c D A := h70
  have h109 : RR A D c := «lemma:8.2» c D A h108
  have h110 : RR A D C := «lemma:8.2» C D A (by bk)
  have h111 : EA A D C A D c := «lemma:Euclid4» A D C A D c h110 h109
  have h113 : EE A C A c := («proposition:04» D A D A C c (by bk) (by bk) h111).1
  have h116 : BE A m C := «lemma:betweennesspreserved» A m A m c C (by bk) (by bk) (by bk) (by bk)
  have h118 : RA A m c := «lemma:ray4» A c m (Or.inr (Or.inr ((show BE A m c by bk)))) (by bk)
  have h119 : RA A m C := «lemma:ray4» A C m (Or.inr (Or.inr (h116))) (by bk)
  have h120 : c = C := «lemma:layoffunique» A m c C h118 h119 (by bk)
  have h121 : PG A B C D := by subst h120; exact h42
  exact h121

end Euclid
