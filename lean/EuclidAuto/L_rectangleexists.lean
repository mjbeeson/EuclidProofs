import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_9_5
import EuclidAuto.L_NChelper
import EuclidAuto.L_collinear5
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_layoff
import EuclidAuto.L_ray5
import EuclidAuto.L_rectangleerect
import EuclidAuto.L_rightangleNC
import EuclidAuto.Prop11B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rectangleexists» (A B P Q R : 𝕄) (h1 : NE A B) (h2 : NE P Q) (h3 : NC A B R) :
    ∃ X Y, (RE A B X Y) ∧ (EE B X P Q) ∧ (OS X A B R) := by
  obtain ⟨E, h4⟩ := «lemma:extension» A B A B h1 h1
  obtain ⟨F, h7⟩ := «lemma:extension» B A A B (by bk) h1
  have h11 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h12 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B E by bk)))))
  have h14 : NC A E R := «lemma:NChelper» A B R A E h3 h11 h12 (by bk)
  obtain ⟨U, h15⟩ := «proposition:11B» A B E R (by bk) h14
  have h18 : NC A B U := «lemma:rightangleNC» A B U (by bk)
  obtain ⟨X, h20⟩ := «lemma:layoff» B U P Q (by bk) h2
  have h23 : RR A B X := «lemma:8.3» A B U X (by bk) (by bk)
  have h25 : CO B A B := Or.inr (Or.inl (show B = B by bk))
  have h26 : CO B A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B A F by bk)))))
  have h28 : NC B F R := «lemma:NChelper» B A R B F (by bk) h25 h26 (by bk)
  obtain ⟨V, h29⟩ := «proposition:11B» B A F R (by bk) h28
  have h32 : NC B A V := «lemma:rightangleNC» B A V (by bk)
  obtain ⟨Y, h34⟩ := «lemma:layoff» A V P Q (by bk) h2
  have h37 : RR B A Y := «lemma:8.3» B A V Y (by bk) (by bk)
  have h38 : RR Y A B := «lemma:8.2» B A Y h37
  have h40 : EE A Y B X := «lemma:congruencetransitive» A Y P Q B X (by bk) (by bk)
  obtain ⟨s, h41⟩ := (show OS U A E R by bk)
  have h44 : CO A E A := Or.inr (Or.inl (show A = A by bk))
  have h46 : CO A B s := «lemma:collinear5» A E A B s (by bk) h44 (by bk) (by bk)
  have h47 : OS U A B R := ⟨s, (show BE U s R by bk), h46, h18⟩
  have h48 : RA B X U := «lemma:ray5» B U X (by bk)
  have h49 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h50 : OS X A B R := «lemma:9.5» U A B R B X h47 h48 h49
  obtain ⟨t, h51⟩ := (show OS V B F R by bk)
  have h54 : CO B F B := Or.inr (Or.inl (show B = B by bk))
  have h56 : CO B A t := «lemma:collinear5» B F B A t (by bk) h54 (by bk) (by bk)
  have h59 : OS V A B R := ⟨t, (show BE V t R by bk), (show CO A B t by bk), (show NC A B V by bk)⟩
  have h60 : RA A Y V := «lemma:ray5» A V Y (by bk)
  have h61 : OS Y A B R := «lemma:9.5» V A B R A Y h59 h60 h11
  obtain ⟨y, h62⟩ := id h61
  obtain ⟨x, h66⟩ := id h50
  have h70 : SS Y X A B := ⟨R, y, x, (show CO A B y by bk), (show CO A B x by bk), (show BE Y y R by bk), (show BE X x R by bk), (show NC A B Y by bk), (show NC A B X by bk)⟩
  have h71 : RE A B X Y := «lemma:rectangleerect» Y A B X h38 h23 h40 h70
  exact ⟨X, Y, (show (RE A B X Y) ∧ (EE B X P Q) ∧ (OS X A B R) by bk)⟩

end Euclid
