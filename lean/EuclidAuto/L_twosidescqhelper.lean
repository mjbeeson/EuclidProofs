import EuclidAuto.Basic
import EuclidAuto.L_3_6c
import EuclidAuto.L_III_02converse
import EuclidAuto.L_collinear4
import EuclidAuto.L_nothreeoncircle
import EuclidAuto.PropIII_02
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:twosidescqhelper» (F A B C D R M V : 𝕄) (h1 : EE F A F B) (h2 : EE F A F C) (h3 : EE F A F D) (h4 : EE F A F R) (h5 : NE F A) (h6 : NE A B) (h7 : NE A D) (h8 : NE B C) (h9 : NE B D) (h10 : NE R B) (h11 : NE R C) (h12 : BE B M D) (h13 : BE A M R) (h14 : BE C V R) (h15 : BE B M V) :
    CR A D B C := by
  obtain ⟨J, h16⟩ := «postulate:Euclid3» F A h5
  have h18 : ON A J := ⟨F, A, F, h16, (show EE F A F A by bk), h5⟩
  have h20 : ON B J := ⟨F, A, F, h16, (show EE F B F A by bk), h5⟩
  have h22 : ON C J := ⟨F, A, F, h16, (show EE F C F A by bk), h5⟩
  have h24 : ON D J := ⟨F, A, F, h16, (show EE F D F A by bk), h5⟩
  have h26 : ON R J := ⟨F, A, F, h16, (show EE F R F A by bk), h5⟩
  have h34 : NC R C B := by
    have hf : (CO R C B) → False := by
      intro h31
      have h33 : C = B := «lemma:nothreeoncircle» J F F A R C B h16 h5 h26 h22 h20 (by bk) h11 h10
      exact (show NE C B by bk) h33
    exact nc_of_not_co hf
  obtain ⟨W, h35⟩ := «postulate:Pasch-outer» B M V R C h15 (by bk) h34
  have h38 : IC W J := «proposition:III.02» J F F A B C W h16 h20 h22 (by bk)
  have h39 : CO A M R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))
  have h41 : CO R M W := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE R M W by bk)))))
  have h45 : CO R A W := «lemma:collinear4» M R A W (by bk) (by bk) (by bk)
  have h47 : BE A W R := «lemma:III.02converse» J F F A A R W h16 h5 h18 h26 (by bk) (by bk) h38
  have h49 : BE A W M := «lemma:3.6c» A W R M h47 (by bk)
  have h53 : NC B D A := by
    have hf : (CO B D A) → False := by
      intro h50
      have h52 : D = A := «lemma:nothreeoncircle» J F F A B D A h16 h5 h20 h24 h18 (by bk) h9 (by bk)
      exact (show NE D A by bk) h52
    exact nc_of_not_co hf
  obtain ⟨Z, h54⟩ := «postulate:Pasch-outer» A W M B D h49 h12 h53
  have h57 : IC Z J := «proposition:III.02» J F F A A D Z h16 h18 h24 (by bk)
  have h58 : CO B W C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B W C by bk)))))
  have h60 : CO B W Z := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B W Z by bk)))))
  have h64 : CO B C Z := «lemma:collinear4» W B C Z (by bk) (by bk) (by bk)
  have h65 : BE B Z C := «lemma:III.02converse» J F F A B C Z h16 h5 h20 h22 h8 h64 h57
  have h66 : CR A D B C := ⟨Z, (show BE A Z D by bk), h65⟩
  exact h66

end Euclid
