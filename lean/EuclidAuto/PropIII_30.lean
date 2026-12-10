import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_Euclid4
import EuclidAuto.L_NChelper
import EuclidAuto.L_RTsymmetric
import EuclidAuto.L_collinearright
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_supplements2
import EuclidAuto.Prop04
import EuclidAuto.Prop05
import EuclidAuto.Prop10
import EuclidAuto.Prop11B
import EuclidAuto.PropIII_02
import EuclidAuto.PropIII_22
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.30» (J G P Q A B K : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON K J) (h5 : NC A B K) :
    ∃ X U V, (ON X J) ∧ (SS X K A B) ∧ (ON U J) ∧ (OS U A X B) ∧ (ON V J) ∧ (OS V X B A) ∧ (ES A U X X V B) := by
  obtain ⟨C, h7⟩ := «proposition:10» A B (by bk)
  have h10 : IC C J := «proposition:III.02» J G P Q A B C h1 h2 h3 (by bk)
  obtain ⟨T, h11⟩ := «proposition:11B» A C B K (by bk) h5
  have h14 : NC A C T := «lemma:rightangleNC» A C T (by bk)
  obtain ⟨x, X, h17⟩ := «postulate:line-circle» J G P Q C T h1 h10 (by bk)
  obtain ⟨v, h20⟩ := (show OS T A B K by bk)
  have h24 : CO A C B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A C B by bk)))))
  have h26 : OS T A B X := ⟨C, (show BE T C X by bk), (show CO A B C by bk), (show NC A B T by bk)⟩
  have h27 : OS X A B T := «lemma:oppositesidesymmetric» T A B X h26
  obtain ⟨w, h28⟩ := id h27
  have h32 : SS X K A B := ⟨T, C, v, (show CO A B C by bk), (show CO A B v by bk), (show BE X C T by bk), (show BE K v T by bk), (show NC A B X by bk), h5⟩
  have h35 : RR B C T := «lemma:collinearright» A C T B (by bk) h24 (by bk)
  have h36 : RR T C A := «lemma:8.2» A C T (by bk)
  have h37 : RR T C B := «lemma:8.2» B C T h35
  have h38 : CO T C X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE T C X by bk)))))
  have h40 : RR X C A := «lemma:collinearright» T C A X h36 h38 (by bk)
  have h41 : RR X C B := «lemma:collinearright» T C B X h37 h38 (by bk)
  have h42 : RR A C X := «lemma:8.2» X C A h40
  have h43 : RR B C X := «lemma:8.2» X C B h41
  have h44 : EA A C X B C X := «lemma:Euclid4» A C X B C X h42 h43
  have h46 : EE A X B X := («proposition:04» C A C B X X (by bk) (by bk) h44).1
  have h49 : TR X A B := (show NC X A B by bk)
  have h50 : IS X A B := ⟨h49, (show EE X A X B by bk)⟩
  have h51 : EA X A B X B A := «proposition:05» X A B h50
  obtain ⟨N, h53⟩ := «proposition:10» A X (by bk)
  have h55 : IC N J := «proposition:III.02» J G P Q A X N h1 h2 (by bk) (by bk)
  have h58 : CO A X A := Or.inr (Or.inl (show A = A by bk))
  have h59 : CO A N X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A N X by bk)))))
  have h62 : NC A N B := «lemma:NChelper» A X B A N (by bk) h58 (by bk) (by bk)
  obtain ⟨y, U, h65⟩ := «postulate:line-circle» J G P Q N B h1 h55 (by bk)
  have h68 : OS B A X U := ⟨N, (show BE B N U by bk), (show CO A X N by bk), (show NC A X B by bk)⟩
  have h69 : OS U A X B := «lemma:oppositesidesymmetric» B A X U h68
  obtain ⟨z, h70⟩ := id h69
  have h75 : CR A X U B := ⟨N, (show BE A N X by bk), (show BE U N B by bk)⟩
  have h76 : RT A U X A B X := «proposition:III.22» J G P Q A U X B h1 h2 (by bk) (by bk) h3 h75 (by bk) (by bk)
  obtain ⟨O, h78⟩ := «proposition:10» X B (by bk)
  have h80 : IC O J := «proposition:III.02» J G P Q X B O h1 (by bk) h3 (by bk)
  have h83 : CO X B X := Or.inr (Or.inl (show X = X by bk))
  have h84 : CO X O B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE X O B by bk)))))
  have h87 : NC X O A := «lemma:NChelper» X B A X O (by bk) h83 (by bk) (by bk)
  obtain ⟨r, V, h90⟩ := «postulate:line-circle» J G P Q O A h1 h80 (by bk)
  have h93 : OS A X B V := ⟨O, (show BE A O V by bk), (show CO X B O by bk), (show NC X B A by bk)⟩
  have h94 : OS V X B A := «lemma:oppositesidesymmetric» A X B V h93
  obtain ⟨s, h95⟩ := id h94
  have h100 : CR X B V A := ⟨O, (show BE X O B by bk), (show BE V O A by bk)⟩
  have h101 : RT X V B X A B := «proposition:III.22» J G P Q X V B A h1 (by bk) (by bk) h3 h2 h100 (by bk) (by bk)
  have h105 : EA A B X X A B := «lemma:equalanglestransitive» A B X X B A X A B (by bk) (by bk)
  have h106 : RT A B X A U X := «lemma:RTsymmetric» A U X A B X h76
  have h107 : RT X A B X V B := «lemma:RTsymmetric» X V B X A B h101
  have h108 : EA A U X X V B := («lemma:supplements2» A B X A U X X A B X V B h106 h105 h107).1
  have h111 : ES A U X X V B := ⟨J, G, P, Q, J, G, P, Q, h1, h2, (show ON U J by bk), (show ON X J by bk), h1, (show ON X J by bk), (show ON V J by bk), h3, (show EE P Q P Q by bk), (show EE A X X B by bk), h108⟩
  exact ⟨X, U, V, (show (ON X J) ∧ (SS X K A B) ∧ (ON U J) ∧ (OS U A X B) ∧ (ON V J) ∧ (OS V X B A) ∧ (ES A U X X V B) by bk)⟩

end Euclid
