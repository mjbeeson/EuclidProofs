import EuclidAuto.Basic
import EuclidAuto.L_III_02converse
import EuclidAuto.L_III_31B
import EuclidAuto.L_NChelper
import EuclidAuto.L_RTsymmetric
import EuclidAuto.L_acuteplusright
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_extension
import EuclidAuto.L_fivehelper
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.Prop10
import EuclidAuto.PropIII_02
import EuclidAuto.PropIII_22
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.31C» (J G P Q A B C : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : OS G B C A) :
    ∃ X Y Z, (RR X Y Z) ∧ (AO X Y Z B A C) := by
  obtain ⟨u, h6⟩ := id h5
  obtain ⟨N, h9⟩ := «proposition:10» B C (by bk)
  have h11 : IC N J := «proposition:III.02» J G P Q B C N h1 h3 h4 (by bk)
  have h13 : CO B C B := Or.inr (Or.inl (show B = B by bk))
  have h14 : CO B N C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B N C by bk)))))
  have h17 : NC B N G := «lemma:NChelper» B C G B N (by bk) h13 (by bk) (by bk)
  obtain ⟨T, h20⟩ := «lemma:extension» G N G N (by bk) (by bk)
  obtain ⟨I, V, h24⟩ := «postulate:line-circle» J G P Q N T h1 h11 (by bk)
  have h28 : RA N G V := ⟨T, (show BE T N V by bk), (show BE T N G by bk)⟩
  have h29 : SS G G B C := «lemma:samesidereflexive» B C G (by bk)
  have h30 : SS G V B C := «lemma:sameside2» G G B C N V h29 h14 h28
  have h32 : OS V B C A := «lemma:planeseparation» V G B C A (by bk) h5
  have h33 : OS A B C V := «lemma:oppositesidesymmetric» V B C A h32
  obtain ⟨R, h34⟩ := id h33
  have h38 : IC R J := «proposition:III.02» J G P Q A V R h1 h2 (by bk) (by bk)
  have h39 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h3
  have h40 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h3
  have h41 : NE P Q := «axiom:nocollapse» G B P Q h39 h40
  have h42 : BE B R C := «lemma:III.02converse» J G P Q B C R h1 h41 h3 h4 (by bk) (by bk) h38
  have h43 : CR B C A V := ⟨R, h42, (show BE A R V by bk)⟩
  have h47 : RT B A C B V C := «proposition:III.22» J G P Q B A C V h1 h3 h2 h4 (by bk) h43 (by bk) (by bk)
  have h48 : AC B V C := «lemma:III.31B» J G P Q V B C h1 (by bk) h3 h4 h30
  obtain ⟨X, Y, Z, h49⟩ := id h48
  obtain ⟨e, f, h, h52⟩ := «lemma:acuteplusright» B V C X Y Z h48 (by bk)
  have h53 : RT B V C B A C := «lemma:RTsymmetric» B A C B V C h47
  have h54 : AO X Y Z B A C := «lemma:fivehelper» B V C X Y Z e f h B A C h52 h53
  exact ⟨X, Y, Z, (show (RR X Y Z) ∧ (AO X Y Z B A C) by bk)⟩

end Euclid
