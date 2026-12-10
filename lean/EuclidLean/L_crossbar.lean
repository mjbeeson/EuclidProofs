import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_3_7b
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_extensionunique
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_raystrict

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
    have h10 : BE A E C := h2
    have h11 : BE A B C := by subst h6; exact h2
    exact h9 h11
  have h16 : NE B A := by
    intro h13
    have h14 : A = B := «lemma:equalitysymmetric» B A h13
    have h15 : CO A B C := Or.inl h14
    exact nc_co_false h5 h15
  have h19 : NE B C := by
    intro h17
    have h18 : CO A B C := Or.inr (Or.inr (Or.inl h17))
    exact nc_co_false h5 h18
  have h20 : NE B U := «lemma:raystrict» B A U h3
  have h21 : NE B V := «lemma:raystrict» B C V h4
  obtain ⟨P, h22⟩ := «lemma:extension» B A B U h16 h20
  obtain ⟨Q, h23⟩ := «lemma:extension» B C B V h19 h21
  have h24 : BE B C Q := h23.1
  have h34 : NC B Q A := by
    have hf : (CO B Q A) → False := by
      intro h25
      have h26 : CO Q B A := («lemma:collinearorder» B Q A h25).1
      have h27 : CO B C Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h24))))
      have h28 : CO Q B C := («lemma:collinearorder» B C Q h27).2.2.1
      have h29 : NE B Q := («lemma:betweennotequal» B C Q h24).2.2
      have h30 : NE Q B := «lemma:inequalitysymmetric» B Q h29
      have h31 : CO B A C := «lemma:collinear4» Q B A C h26 h28 h30
      have h32 : CO A B C := («lemma:collinearorder» B A C h31).1
      have h33 : NC A B C := h5
      exact nc_co_false h33 h32
    exact nc_of_not_co hf
  obtain ⟨F, h35⟩ := «postulate:Pasch-outer» A E C B Q h2 h24 h34
  have h36 : BE A F Q := h35.1
  have h37 : BE B E F := h35.2
  have h38 : BE B A P := h22.1
  have h39 : BE Q F A := «axiom:betweennesssymmetry» A F Q h36
  have h48 : NC B P Q := by
    have hf : (CO B P Q) → False := by
      intro h40
      have h41 : CO P B Q := («lemma:collinearorder» B P Q h40).1
      have h42 : CO B A P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h38))))
      have h43 : CO P B A := («lemma:collinearorder» B A P h42).2.2.1
      have h44 : NE B P := («lemma:betweennotequal» B A P h38).2.2
      have h45 : NE P B := «lemma:inequalitysymmetric» B P h44
      have h46 : CO B Q A := «lemma:collinear4» P B Q A h41 h43 h45
      have h47 : NC B Q A := h34
      exact nc_co_false h47 h46
    exact nc_of_not_co hf
  obtain ⟨W, h49⟩ := «postulate:Pasch-outer» Q F A B P h39 h38 h48
  have h50 : BE B F W := h49.2
  have h51 : BE B E W := «lemma:3.6b» B E F W h37 h50
  have h52 : RA B A U := h3
  obtain ⟨J, h53⟩ := id h52
  have h54 : BE J B A := h53.2
  have h55 : BE J B U := h53.1
  have h56 : EE A P P A := «cn:equalityreverse» A P
  have h57 : EE A P B U := h22.2
  have h58 : EE B U A P := «lemma:congruencesymmetric» A P B U h57
  have h59 : EE B U P A := «lemma:congruencetransitive» B U A P P A h58 h56
  have h60 : EE P A B U := «lemma:congruencesymmetric» B U P A h59
  have h61 : BE P A B := «axiom:betweennesssymmetry» B A P h38
  have h62 : LT B U P B := ⟨A, h61, h60⟩
  have h63 : EE P B B P := «cn:equalityreverse» P B
  have h64 : LT B U B P := «lemma:lessthancongruence» B U P B B P h62 h63
  obtain ⟨S, h65⟩ := id h64
  have h66 : BE B S P := h65.1
  have h67 : EE B S B U := h65.2
  have h68 : BE J B P := «lemma:3.7b» J B A P h54 h38
  have h69 : BE J B S := «axiom:innertransitivity» J B P S h68 h66
  have h70 : S = U := «lemma:extensionunique» J B S U h69 h55 h67
  have h71 : BE B U P := by subst h70; exact h66
  obtain ⟨K, h72⟩ := id h4
  have h73 : BE K B C := h72.2
  have h74 : BE K B V := h72.1
  have h75 : EE C Q B V := h23.2
  have h76 : EE B V C Q := «lemma:congruencesymmetric» C Q B V h75
  have h77 : EE C Q Q C := «cn:equalityreverse» C Q
  have h78 : EE B V Q C := «lemma:congruencetransitive» B V C Q Q C h76 h77
  have h79 : EE Q C B V := «lemma:congruencesymmetric» B V Q C h78
  have h80 : BE Q C B := «axiom:betweennesssymmetry» B C Q h24
  have h81 : LT B V Q B := ⟨C, h80, h79⟩
  have h82 : EE Q B B Q := «cn:equalityreverse» Q B
  have h83 : LT B V B Q := «lemma:lessthancongruence» B V Q B B Q h81 h82
  obtain ⟨R, h84⟩ := id h83
  have h85 : BE B R Q := h84.1
  have h86 : EE B R B V := h84.2
  have h87 : BE K B Q := «lemma:3.7b» K B C Q h73 h24
  have h88 : BE K B R := «axiom:innertransitivity» K B Q R h87 h85
  have h89 : R = V := «lemma:extensionunique» K B R V h88 h74 h86
  have h90 : BE B V Q := by subst h89; exact h85
  have h91 : BE B V Q := h90
  have h92 : BE Q W P := h49.1
  have h96 : NC Q P B := by
    have hf : (CO Q P B) → False := by
      intro h93
      have h94 : CO B P Q := («lemma:collinearorder» Q P B h93).2.2.2.2
      have h95 : NC B P Q := h48
      exact nc_co_false h95 h94
    exact nc_of_not_co hf
  obtain ⟨M, h97⟩ := «postulate:Pasch-inner» Q W P B U h92 h71 h96
  have h98 : BE Q M U := h97.1
  have h99 : BE U M Q := «axiom:betweennesssymmetry» Q M U h98
  have h110 : NC U Q B := by
    have hf : (CO U Q B) → False := by
      intro h100
      have h101 : CO B U P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h71))))
      have h102 : CO B U Q := («lemma:collinearorder» U Q B h100).2.2.1
      have h103 : NE B U := («lemma:betweennotequal» J B U h55).1
      have h104 : CO U B P := («lemma:collinearorder» B U P h101).1
      have h105 : CO U B Q := («lemma:collinearorder» B U Q h102).1
      have h106 : NE U B := «lemma:inequalitysymmetric» B U h103
      have h107 : CO B P Q := «lemma:collinear4» U B P Q h104 h105 h106
      have h108 : CO Q P B := («lemma:collinearorder» B P Q h107).2.2.2.2
      have h109 : NC Q P B := h96
      exact nc_co_false h109 h108
    exact nc_of_not_co hf
  obtain ⟨H, h111⟩ := «postulate:Pasch-inner» U M Q B V h99 h91 h110
  have h112 : BE U H V := h111.1
  have h113 : NE B E := h12
  have h116 : NE E B := by
    intro h114
    have h115 : B = E := «lemma:equalitysymmetric» E B h114
    exact h12 h115
  obtain ⟨N, h117⟩ := «lemma:extension» E B B E h116 h113
  have h118 : BE E B N := h117.1
  have h119 : BE N B E := «axiom:betweennesssymmetry» E B N h118
  have h120 : BE B M W := h97.2
  have h121 : BE B H M := h111.2
  have h122 : BE B H W := «lemma:3.6b» B H M W h121 h120
  have h123 : BE N B E := h119
  have h124 : BE B E W := h51
  have h125 : BE N B W := «lemma:3.7b» N B E W h123 h124
  have h126 : BE N B H := «axiom:innertransitivity» N B W H h125 h122
  have h127 : RA B E H := ⟨N, h126, h123⟩
  have h128 : (RA B E H) ∧ (BE U H V) := ⟨h127, h112⟩
  exact ⟨H, h128⟩

end Euclid
