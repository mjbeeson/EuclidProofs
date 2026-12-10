import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_Playfair
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_collinearparallel2
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.Prop31
import EuclidLean.Prop33

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:triangletoparallelogram» (D C E F A : 𝕄) (h1 : PR D C E F) (h2 : CO E F A) :
    ∃ X, (PG A X C D) ∧ (CO E F X) := by
  have h3 : NC D C E := («lemma:parallelNC» D C E F h1).1
  have h4 : NE D C := («lemma:NCdistinct» D C E h3).1
  have h5 : NE C D := «lemma:inequalitysymmetric» D C h4
  obtain ⟨B, h6⟩ := «lemma:extension» C D C D h5 h5
  have h7 : BE C D B := h6.1
  have h8 : BE B D C := «axiom:betweennesssymmetry» C D B h7
  have h9 : NC C E F := («lemma:parallelNC» D C E F h1).2.2.1
  have h10 : NE E F := («lemma:NCdistinct» C E F h9).2.1
  have h19 : NC B C A := by
    have hf : (CO B C A) → False := by
      intro h11
      have h12 : CO C D B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
      have h13 : CO B C D := («lemma:collinearorder» C D B h12).2.2.1
      have h14 : NE B C := («lemma:betweennotequal» B D C h8).2.2
      have h15 : CO C A D := «lemma:collinear4» B C A D h11 h13 h14
      have h16 : CO D C A := («lemma:collinearorder» C A D h15).2.2.1
      have h17 : ME D C E F := ⟨A, h4, h10, h16, h2⟩
      obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h18'⟩ := id h1
      have h18 : ¬(ME D C E F) := h18'.2.2.2.2.2.2.2.2.1
      exact h18 h17
    exact nc_of_not_co hf
  obtain ⟨c, b, M, h20⟩ := «proposition:31» B D C A h8 h19
  have h21 : BE c A b := h20.1
  have h22 : PR c b B C := h20.2.2.2.2.2.2.2.1
  have h23 : BE c M C := h20.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h24 : BE B M b := h20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h25 : BE b M B := «axiom:betweennesssymmetry» B M b h24
  have h26 : NC b B C := («lemma:parallelNC» c b B C h22).2.2.1
  obtain ⟨R, h27⟩ := «postulate:Pasch-inner» b M B C D h25 h7 h26
  have h28 : BE C R M := h27.2
  have h29 : BE C M c := «axiom:betweennesssymmetry» c M C h23
  have h30 : BE C R c := «lemma:3.6b» C R M c h28 h29
  have h31 : BE b A c := «axiom:betweennesssymmetry» c A b h21
  have h32 : NC c b C := («lemma:parallelNC» c b B C h22).2.2.2
  have h33 : NC b c C := («lemma:NCorder» c b C h32).1
  obtain ⟨Q, h34⟩ := «postulate:Pasch-inner» b A c C R h31 h30 h33
  have h35 : BE b Q R := h34.1
  have h36 : BE b R D := h27.1
  have h37 : BE b Q D := «lemma:3.6b» b Q R D h35 h36
  have h38 : BE C Q A := h34.2
  have h39 : CO C D B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
  have h40 : CO B C D := («lemma:collinearorder» C D B h39).2.2.1
  have h41 : PR c b D C := «lemma:collinearparallel» c b B C D h22 h40 h4
  have h42 : PR D C c b := «lemma:parallelsymmetric» c b D C h41
  have h43 : CO c A b := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21))))
  have h44 : CO c b A := («lemma:collinearorder» c A b h43).2.2.2.1
  have h45 : NE A b := («lemma:betweennotequal» c A b h21).1
  have h46 : PR D C A b := «lemma:collinearparallel» D C c b A h42 h44 h45
  have h47 : PR A b D C := «lemma:parallelsymmetric» D C A b h46
  have h48 : PR b A C D := («lemma:parallelflip» A b D C h47).2.2
  have h49 : EE A b B D := h20.2.2.2.2.2.2.2.2.2.1
  have h50 : EE D B C D := h6.2
  have h51 : EE B D D B := «cn:equalityreverse» B D
  have h52 : EE A b D B := «lemma:congruencetransitive» A b B D D B h49 h51
  have h53 : EE A b C D := «lemma:congruencetransitive» A b D B C D h52 h50
  have h54 : EE b A C D := («lemma:congruenceflip» A b C D h53).2.1
  have h55 : BE b Q D := h37
  have h56 : BE A Q C := «axiom:betweennesssymmetry» C Q A h38
  have h57 : (PR b C A D) ∧ (EE b C A D) := «proposition:33» b A C D Q h48 h54 h55 h56
  have h58 : PR b C A D := h57.1
  have h59 : PR A b C D := («lemma:parallelflip» b A C D h48).1
  have h60 : PR A D b C := «lemma:parallelsymmetric» b C A D h58
  have h61 : PG A b C D := ⟨h59, h60⟩
  have h62 : PR D C A b := h46
  have h63 : PR D C E F := h1
  have h64 : CO E F A := h2
  have h65 : E = E := «cn:equalityreflexive» E
  have h66 : CO E F E := Or.inr (Or.inl h65)
  have h85 : CO E F b := by
    have hor : (A = F) ∨ (NE A F) := Classical.byCases (fun h : A = F => Or.inl h) (fun h => Or.inr h)
    rcases hor with h68 | h77
    · have h69 : PR D C E F := h1
      have h70 : NE F E := «lemma:inequalitysymmetric» E F h10
      have h71 : NE A E := by subst h68; exact h70
      have h72 : PR D C A E := «lemma:collinearparallel2» D C E F A E h69 h64 h66 h71
      have h73 : CO A b E := «lemma:Playfair» D C A b E h62 h72
      have h74 : CO F b E := by subst h68; exact h73
      have h75 : CO E F b := («lemma:collinearorder» F b E h74).2.2.1
      exact h75
    · have h78 : PR D C A F := «lemma:collinearparallel» D C E F A h63 h64 h77
      have h79 : CO A b F := «lemma:Playfair» D C A b F h62 h78
      have h80 : CO A F b := («lemma:collinearorder» A b F h79).2.2.2.1
      have h81 : CO A F E := («lemma:collinearorder» E F A h64).2.2.2.2
      have h82 : CO F b E := «lemma:collinear4» A F b E h80 h81 h77
      have h83 : CO E F b := («lemma:collinearorder» F b E h82).2.2.1
      exact h83
  have h86 : (PG A b C D) ∧ (CO E F b) := ⟨h61, h85⟩
  exact ⟨b, h86⟩

end Euclid
