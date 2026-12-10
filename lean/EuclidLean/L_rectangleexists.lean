import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_9_5
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_ray5
import EuclidLean.L_rectangleerect
import EuclidLean.L_rightangleNC
import EuclidLean.Prop11B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rectangleexists» (A B P Q R : 𝕄) (h1 : NE A B) (h2 : NE P Q) (h3 : NC A B R) :
    ∃ X Y, (RE A B X Y) ∧ (EE B X P Q) ∧ (OS X A B R) := by
  obtain ⟨E, h4⟩ := «lemma:extension» A B A B h1 h1
  have h5 : BE A B E := h4.1
  have h6 : NE B A := «lemma:inequalitysymmetric» A B h1
  obtain ⟨F, h7⟩ := «lemma:extension» B A A B h6 h1
  have h8 : BE B A F := h7.1
  have h9 : A = A := «cn:equalityreflexive» A
  have h10 : B = B := «cn:equalityreflexive» B
  have h11 : CO A B A := Or.inr (Or.inl h9)
  have h12 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h13 : NE A E := («lemma:betweennotequal» A B E h5).2.2
  have h14 : NC A E R := «lemma:NChelper» A B R A E h3 h11 h12 h13
  obtain ⟨U, h15⟩ := «proposition:11B» A B E R h5 h14
  have h16 : RR A B U := h15.1
  have h17 : OS U A E R := h15.2
  have h18 : NC A B U := «lemma:rightangleNC» A B U h16
  have h19 : NE B U := («lemma:NCdistinct» A B U h18).2.1
  obtain ⟨X, h20⟩ := «lemma:layoff» B U P Q h19 h2
  have h21 : RA B U X := h20.1
  have h22 : EE B X P Q := h20.2
  have h23 : RR A B X := «lemma:8.3» A B U X h16 h21
  have h24 : NC B A R := («lemma:NCorder» A B R h3).1
  have h25 : CO B A B := Or.inr (Or.inl h10)
  have h26 : CO B A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
  have h27 : NE B F := («lemma:betweennotequal» B A F h8).2.2
  have h28 : NC B F R := «lemma:NChelper» B A R B F h24 h25 h26 h27
  obtain ⟨V, h29⟩ := «proposition:11B» B A F R h8 h28
  have h30 : RR B A V := h29.1
  have h31 : OS V B F R := h29.2
  have h32 : NC B A V := «lemma:rightangleNC» B A V h30
  have h33 : NE A V := («lemma:NCdistinct» B A V h32).2.1
  obtain ⟨Y, h34⟩ := «lemma:layoff» A V P Q h33 h2
  have h35 : RA A V Y := h34.1
  have h36 : EE A Y P Q := h34.2
  have h37 : RR B A Y := «lemma:8.3» B A V Y h30 h35
  have h38 : RR Y A B := «lemma:8.2» B A Y h37
  have h39 : EE P Q B X := «lemma:congruencesymmetric» B X P Q h22
  have h40 : EE A Y B X := «lemma:congruencetransitive» A Y P Q B X h36 h39
  obtain ⟨s, h41⟩ := id h17
  have h42 : BE U s R := h41.1
  have h43 : CO A E s := h41.2.1
  have h44 : CO A E A := Or.inr (Or.inl h9)
  have h45 : CO A E B := («lemma:collinearorder» A B E h12).2.2.2.1
  have h46 : CO A B s := «lemma:collinear5» A E A B s h13 h44 h45 h43
  have h47 : OS U A B R := ⟨s, h42, h46, h18⟩
  have h48 : RA B X U := «lemma:ray5» B U X h21
  have h49 : CO A B B := Or.inr (Or.inr (Or.inl h10))
  have h50 : OS X A B R := «lemma:9.5» U A B R B X h47 h48 h49
  obtain ⟨t, h51⟩ := id h31
  have h52 : BE V t R := h51.1
  have h53 : CO B F t := h51.2.1
  have h54 : CO B F B := Or.inr (Or.inl h10)
  have h55 : CO B F A := («lemma:collinearorder» B A F h26).2.2.2.1
  have h56 : CO B A t := «lemma:collinear5» B F B A t h27 h54 h55 h53
  have h57 : CO A B t := («lemma:collinearorder» B A t h56).1
  have h58 : NC A B V := («lemma:NCorder» B A V h32).1
  have h59 : OS V A B R := ⟨t, h52, h57, h58⟩
  have h60 : RA A Y V := «lemma:ray5» A V Y h35
  have h61 : OS Y A B R := «lemma:9.5» V A B R A Y h59 h60 h11
  obtain ⟨y, h62⟩ := id h61
  have h63 : BE Y y R := h62.1
  have h64 : CO A B y := h62.2.1
  have h65 : NC A B Y := h62.2.2
  obtain ⟨x, h66⟩ := id h50
  have h67 : BE X x R := h66.1
  have h68 : CO A B x := h66.2.1
  have h69 : NC A B X := h66.2.2
  have h70 : SS Y X A B := ⟨R, y, x, h64, h68, h63, h67, h65, h69⟩
  have h71 : RE A B X Y := «lemma:rectangleerect» Y A B X h38 h23 h40 h70
  have h72 : (RE A B X Y) ∧ (EE B X P Q) ∧ (OS X A B R) := ⟨h71, h22, h50⟩
  exact ⟨X, Y, h72⟩

end Euclid
