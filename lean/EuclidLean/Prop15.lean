import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.L_supplements

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:15» (A E B C D : 𝕄) (h1 : BE A E B) (h2 : BE C E D) (h3 : NC A E C) :
    (EA A E C D E B) ∧ (EA C E B A E D) := by
  have h4 : NE E D := («lemma:betweennotequal» C E D h2).1
  have h5 : NE D E := «lemma:inequalitysymmetric» E D h4
  have h6 : NE E B := («lemma:betweennotequal» A E B h1).1
  have h7 : NE B E := «lemma:inequalitysymmetric» E B h6
  have h17 : NC B E D := by
    have hf : (CO B E D) → False := by
      intro h8
      have h9 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      have h10 : CO B E A := («lemma:collinearorder» A E B h9).2.2.2.2
      have h11 : CO E A D := «lemma:collinear4» B E A D h10 h8 h7
      have h12 : CO C E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      have h13 : CO D E C := («lemma:collinearorder» C E D h12).2.2.2.2
      have h14 : CO D E A := («lemma:collinearorder» E A D h11).2.2.1
      have h15 : CO E C A := «lemma:collinear4» D E C A h13 h14 h5
      have h16 : CO A E C := («lemma:collinearorder» E C A h15).2.2.1
      exact nc_co_false h3 h16
    exact nc_of_not_co hf
  have h18 : D = D := «cn:equalityreflexive» D
  have h19 : B = B := «cn:equalityreflexive» B
  have h20 : C = C := «cn:equalityreflexive» C
  have h21 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl h18)) h4
  have h22 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl h19)) h6
  have h23 : BE B E A := «axiom:betweennesssymmetry» A E B h1
  have h24 : SU B E D D A := ⟨h21, h23⟩
  have h25 : BE D E C := «axiom:betweennesssymmetry» C E D h2
  have h26 : SU D E B B C := ⟨h22, h25⟩
  have h34 : NC A E D := by
    have hf : (CO A E D) → False := by
      intro h27
      have h28 : CO C E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      have h29 : CO D E C := («lemma:collinearorder» C E D h28).2.2.2.2
      have h30 : CO D E A := («lemma:collinearorder» A E D h27).2.2.2.2
      have h31 : NE D E := h5
      have h32 : CO E C A := «lemma:collinear4» D E C A h29 h30 h31
      have h33 : CO A E C := («lemma:collinearorder» E C A h32).2.2.1
      exact nc_co_false h3 h33
    exact nc_of_not_co hf
  have h35 : EA B E D D E B := «lemma:ABCequalsCBA» B E D h17
  have h36 : EA D E A B E C := «lemma:supplements» B E D D E B D A B C h35 h24 h26
  have h43 : NC B E C := by
    have hf : (CO B E C) → False := by
      intro h37
      have h38 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      have h39 : CO B E A := («lemma:collinearorder» A E B h38).2.2.2.2
      have h40 : NE B E := h7
      have h41 : CO E A C := «lemma:collinear4» B E A C h39 h37 h40
      have h42 : CO A E C := («lemma:collinearorder» E A C h41).1
      exact nc_co_false h3 h42
    exact nc_of_not_co hf
  have h44 : EA B E C C E B := «lemma:ABCequalsCBA» B E C h43
  have h45 : EA D E A C E B := «lemma:equalanglestransitive» D E A B E C C E B h36 h44
  have h46 : EA A E D D E A := «lemma:ABCequalsCBA» A E D h34
  have h47 : EA A E D C E B := «lemma:equalanglestransitive» A E D D E A C E B h46 h45
  have h48 : EA C E B A E D := «lemma:equalanglessymmetric» A E D C E B h47
  have h52 : NE E C := by
    intro h50
    have h51 : CO B E C := Or.inr (Or.inr (Or.inl h50))
    exact nc_co_false h43 h51
  have h53 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl h20)) h52
  have h54 : SU B E C C A := ⟨h53, h23⟩
  have h55 : BE C E D := «axiom:betweennesssymmetry» D E C h25
  have h56 : SU C E B B D := ⟨h22, h55⟩
  have h64 : NC A E C := by
    have hf : (CO A E C) → False := by
      intro h57
      have h58 : CO D E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25))))
      have h59 : CO C E D := («lemma:collinearorder» D E C h58).2.2.2.2
      have h60 : CO C E A := («lemma:collinearorder» A E C h57).2.2.2.2
      have h61 : NE C E := («lemma:betweennotequal» C E D h55).2.1
      have h62 : CO E D A := «lemma:collinear4» C E D A h59 h60 h61
      have h63 : CO A E D := («lemma:collinearorder» E D A h62).2.2.1
      exact nc_co_false h34 h63
    exact nc_of_not_co hf
  have h65 : EA B E C C E B := «lemma:ABCequalsCBA» B E C h43
  have h66 : EA C E A B E D := «lemma:supplements» B E C C E B C A B D h65 h54 h56
  have h73 : NC B E D := by
    have hf : (CO B E D) → False := by
      intro h67
      have h68 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      have h69 : CO B E A := («lemma:collinearorder» A E B h68).2.2.2.2
      have h70 : NE B E := h7
      have h71 : CO E A D := «lemma:collinear4» B E A D h69 h67 h70
      have h72 : CO A E D := («lemma:collinearorder» E A D h71).1
      exact nc_co_false h34 h72
    exact nc_of_not_co hf
  have h74 : EA B E D D E B := «lemma:ABCequalsCBA» B E D h73
  have h75 : EA C E A D E B := «lemma:equalanglestransitive» C E A B E D D E B h66 h74
  have h76 : EA A E C C E A := «lemma:ABCequalsCBA» A E C h64
  have h77 : EA A E C D E B := «lemma:equalanglestransitive» A E C C E A D E B h76 h75
  have h78 : (EA A E C D E B) ∧ (EA C E B A E D) := ⟨h77, h48⟩
  exact h78

end Euclid
