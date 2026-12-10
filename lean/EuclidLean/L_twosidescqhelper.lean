import EuclidLean.Basic
import EuclidLean.L_3_6c
import EuclidLean.L_III_02converse
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_nothreeoncircle
import EuclidLean.PropIII_02

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:twosidescqhelper» (F A B C D R M V : 𝕄) (h1 : EE F A F B) (h2 : EE F A F C) (h3 : EE F A F D) (h4 : EE F A F R) (h5 : NE F A) (h6 : NE A B) (h7 : NE A D) (h8 : NE B C) (h9 : NE B D) (h10 : NE R B) (h11 : NE R C) (h12 : BE B M D) (h13 : BE A M R) (h14 : BE C V R) (h15 : BE B M V) :
    CR A D B C := by
  obtain ⟨J, h16⟩ := «postulate:Euclid3» F A h5
  have h17 : EE F A F A := «cn:congruencereflexive» F A
  have h18 : ON A J := ⟨F, A, F, h16, h17, h5⟩
  have h19 : EE F B F A := «lemma:congruencesymmetric» F A F B h1
  have h20 : ON B J := ⟨F, A, F, h16, h19, h5⟩
  have h21 : EE F C F A := «lemma:congruencesymmetric» F A F C h2
  have h22 : ON C J := ⟨F, A, F, h16, h21, h5⟩
  have h23 : EE F D F A := «lemma:congruencesymmetric» F A F D h3
  have h24 : ON D J := ⟨F, A, F, h16, h23, h5⟩
  have h25 : EE F R F A := «lemma:congruencesymmetric» F A F R h4
  have h26 : ON R J := ⟨F, A, F, h16, h25, h5⟩
  have h27 : NE C B := «lemma:inequalitysymmetric» B C h8
  have h28 : NE B A := «lemma:inequalitysymmetric» A B h6
  have h29 : NE D A := «lemma:inequalitysymmetric» A D h7
  have h30 : BE R V C := «axiom:betweennesssymmetry» C V R h14
  have h34 : NC R C B := by
    have hf : (CO R C B) → False := by
      intro h31
      have h32 : CO B R C := («lemma:collinearorder» R C B h31).2.2.1
      have h33 : C = B := «lemma:nothreeoncircle» J F F A R C B h16 h5 h26 h22 h20 h32 h11 h10
      exact h27 h33
    exact nc_of_not_co hf
  obtain ⟨W, h35⟩ := «postulate:Pasch-outer» B M V R C h15 h30 h34
  have h36 : BE B W C := h35.1
  have h37 : BE R M W := h35.2
  have h38 : IC W J := «proposition:III.02» J F F A B C W h16 h20 h22 h36
  have h39 : CO A M R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))
  have h40 : CO M R A := («lemma:collinearorder» A M R h39).2.1
  have h41 : CO R M W := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h37))))
  have h42 : CO M R W := («lemma:collinearorder» R M W h41).1
  have h43 : NE M R := («lemma:betweennotequal» A M R h13).1
  have h44 : NE A R := («lemma:betweennotequal» A M R h13).2.2
  have h45 : CO R A W := «lemma:collinear4» M R A W h40 h42 h43
  have h46 : CO A R W := («lemma:collinearorder» R A W h45).1
  have h47 : BE A W R := «lemma:III.02converse» J F F A A R W h16 h5 h18 h26 h44 h46 h38
  have h48 : BE W M R := «axiom:betweennesssymmetry» R M W h37
  have h49 : BE A W M := «lemma:3.6c» A W R M h47 h48
  have h53 : NC B D A := by
    have hf : (CO B D A) → False := by
      intro h50
      have h51 : CO A B D := («lemma:collinearorder» B D A h50).2.2.1
      have h52 : D = A := «lemma:nothreeoncircle» J F F A B D A h16 h5 h20 h24 h18 h51 h9 h28
      exact h29 h52
    exact nc_of_not_co hf
  obtain ⟨Z, h54⟩ := «postulate:Pasch-outer» A W M B D h49 h12 h53
  have h55 : BE A Z D := h54.1
  have h56 : BE B W Z := h54.2
  have h57 : IC Z J := «proposition:III.02» J F F A A D Z h16 h18 h24 h55
  have h58 : CO B W C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h36))))
  have h59 : CO W B C := («lemma:collinearorder» B W C h58).1
  have h60 : CO B W Z := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h56))))
  have h61 : CO W B Z := («lemma:collinearorder» B W Z h60).1
  have h62 : NE B W := («lemma:betweennotequal» B W Z h56).2.1
  have h63 : NE W B := «lemma:inequalitysymmetric» B W h62
  have h64 : CO B C Z := «lemma:collinear4» W B C Z h59 h61 h63
  have h65 : BE B Z C := «lemma:III.02converse» J F F A B C Z h16 h5 h20 h22 h8 h64 h57
  have h66 : CR A D B C := ⟨Z, h55, h65⟩
  exact h66

end Euclid
