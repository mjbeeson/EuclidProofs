import EuclidLean.Basic
import EuclidLean.L_angledistinct
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.Prop27

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:27B» (A E F D : 𝕄) (h1 : EA A E F E F D) (h2 : OS A E F D) :
    PR A E F D := by
  have h3 : NE A E := («lemma:angledistinct» A E F E F D h1).1
  obtain ⟨B, h4⟩ := «lemma:extension» A E A E h3 h3
  have h5 : BE A E B := h4.1
  have h6 : NE F D := («lemma:angledistinct» A E F E F D h1).2.2.2.2.1
  have h7 : NE D F := «lemma:inequalitysymmetric» F D h6
  obtain ⟨C, h8⟩ := «lemma:extension» D F F D h7 h6
  have h9 : BE D F C := h8.1
  have h10 : BE C F D := «axiom:betweennesssymmetry» D F C h9
  have h11 : PR A B C D := «proposition:27» A E B C F D h5 h10 h1 h2
  have h12 : CO D F C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
  have h13 : CO C D F := («lemma:collinearorder» D F C h12).2.2.1
  have h14 : PR A B F D := «lemma:collinearparallel» A B C D F h11 h13 h6
  have h15 : PR F D A B := «lemma:parallelsymmetric» A B F D h14
  have h16 : PR F D B A := («lemma:parallelflip» F D A B h15).2.1
  have h17 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h18 : CO B A E := («lemma:collinearorder» A E B h17).2.2.1
  have h19 : NE A E := («lemma:betweennotequal» A E B h5).2.1
  have h20 : NE E A := «lemma:inequalitysymmetric» A E h19
  have h21 : PR F D E A := «lemma:collinearparallel» F D B A E h16 h18 h20
  have h22 : PR F D A E := («lemma:parallelflip» F D E A h21).2.1
  have h23 : PR A E F D := «lemma:parallelsymmetric» F D A E h22
  exact h23

end Euclid
