import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_3_7b
import EuclidAuto.L_collinear4
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_extensionunique
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_raystrict
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:crossbar» (A B C E U V : 𝕄) (h1 : TR A B C) (h2 : BE A E C) (h3 : RA B A U) (h4 : RA B C V) :
    ∃ X, (RA B E X) ∧ (BE U X V) := by
  have h5 : NC A B C := h1
  have h12 : NE B E := by
    intro h6
    have h9 : ¬(BE A B C) := by
      intro h7
      have h8 : CO A B C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
      exact nc_co_false h5 h8
    have h11 : BE A B C := by subst h6; exact h2
    exact h9 h11
  have h16 : NE B A := by
    intro h13
    have h15 : CO A B C := Or.inl (show A = B by bk)
    exact nc_co_false h5 h15
  have h19 : NE B C := by
    intro h17
    have h18 : CO A B C := Or.inr (Or.inr (Or.inl h17))
    exact nc_co_false h5 h18
  have h20 : NE B U := «lemma:raystrict» B A U h3
  have h21 : NE B V := «lemma:raystrict» B C V h4
  obtain ⟨P, h22⟩ := «lemma:extension» B A B U h16 h20
  obtain ⟨Q, h23⟩ := «lemma:extension» B C B V h19 h21
  have h34 : NC B Q A := by
    have hf : (CO B Q A) → False := by
      intro h25
      have h27 : CO B C Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B C Q by bk)))))
      have h31 : CO B A C := «lemma:collinear4» Q B A C (by bk) (by bk) (by bk)
      exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
    exact nc_of_not_co hf
  obtain ⟨F, h35⟩ := «postulate:Pasch-outer» A E C B Q h2 (by bk) h34
  have h48 : NC B P Q := by
    have hf : (CO B P Q) → False := by
      intro h40
      have h42 : CO B A P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B A P by bk)))))
      have h46 : CO B Q A := «lemma:collinear4» P B Q A (by bk) (by bk) (by bk)
      exact nc_co_false (show NC B Q A by bk) h46
    exact nc_of_not_co hf
  obtain ⟨W, h49⟩ := «postulate:Pasch-outer» Q F A B P (by bk) (by bk) h48
  have h51 : BE B E W := «lemma:3.6b» B E F W (by bk) (by bk)
  obtain ⟨J, h53⟩ := (show RA B A U by bk)
  have h56 : EE A P P A := «cn:equalityreverse» A P
  have h59 : EE B U P A := «lemma:congruencetransitive» B U A P P A (by bk) h56
  have h62 : LT B U P B := ⟨A, (show BE P A B by bk), (show EE P A B U by bk)⟩
  have h63 : EE P B B P := «cn:equalityreverse» P B
  have h64 : LT B U B P := «lemma:lessthancongruence» B U P B B P h62 h63
  obtain ⟨S, h65⟩ := id h64
  have h68 : BE J B P := «lemma:3.7b» J B A P (by bk) (by bk)
  have h69 : BE J B S := «axiom:innertransitivity» J B P S h68 (by bk)
  have h70 : S = U := «lemma:extensionunique» J B S U h69 (by bk) (by bk)
  have h71 : BE B U P := by have hr := (show BE B S P by bk); subst h70; exact hr
  obtain ⟨K, h72⟩ := id h4
  have h77 : EE C Q Q C := «cn:equalityreverse» C Q
  have h78 : EE B V Q C := «lemma:congruencetransitive» B V C Q Q C (by bk) h77
  have h81 : LT B V Q B := ⟨C, (show BE Q C B by bk), (show EE Q C B V by bk)⟩
  have h82 : EE Q B B Q := «cn:equalityreverse» Q B
  have h83 : LT B V B Q := «lemma:lessthancongruence» B V Q B B Q h81 h82
  obtain ⟨R, h84⟩ := id h83
  have h87 : BE K B Q := «lemma:3.7b» K B C Q (by bk) (by bk)
  have h88 : BE K B R := «axiom:innertransitivity» K B Q R h87 (by bk)
  have h89 : R = V := «lemma:extensionunique» K B R V h88 (by bk) (by bk)
  have h90 : BE B V Q := by have hr := (show BE B R Q by bk); subst h89; exact hr
  have h96 : NC Q P B := by
    have hf : (CO Q P B) → False := by
      intro h93
      exact nc_co_false (show NC B P Q by bk) (show CO B P Q by bk)
    exact nc_of_not_co hf
  obtain ⟨M, h97⟩ := «postulate:Pasch-inner» Q W P B U (by bk) h71 h96
  have h110 : NC U Q B := by
    have hf : (CO U Q B) → False := by
      intro h100
      have h101 : CO B U P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h71))))
      have h107 : CO B P Q := «lemma:collinear4» U B P Q (by bk) (by bk) (by bk)
      exact nc_co_false (show NC Q P B by bk) (show CO Q P B by bk)
    exact nc_of_not_co hf
  obtain ⟨H, h111⟩ := «postulate:Pasch-inner» U M Q B V (by bk) (by bk) h110
  have h116 : NE E B := by
    intro h114
    exact h12 (show B = E by bk)
  obtain ⟨N, h117⟩ := «lemma:extension» E B B E h116 (by bk)
  have h122 : BE B H W := «lemma:3.6b» B H M W (by bk) (by bk)
  have h125 : BE N B W := «lemma:3.7b» N B E W (by bk) (by bk)
  have h126 : BE N B H := «axiom:innertransitivity» N B W H h125 h122
  have h127 : RA B E H := ⟨N, h126, (show BE N B E by bk)⟩
  exact ⟨H, (show (RA B E H) ∧ (BE U H V) by bk)⟩

end Euclid
