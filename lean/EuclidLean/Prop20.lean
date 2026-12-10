import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.Prop05
import EuclidLean.Prop19

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:20» (A B C : 𝕄) (h1 : TR A B C) :
    TG B A A C B C := by
  have h2 : NC A B C := h1
  have h6 : NE B A := by
    intro h3
    have h4 : CO B A C := Or.inl h3
    have h5 : CO A B C := («lemma:collinearorder» B A C h4).1
    exact nc_co_false h2 h5
  have h9 : NE B C := by
    intro h7
    have h8 : CO A B C := Or.inr (Or.inr (Or.inl h7))
    exact nc_co_false h2 h8
  have h10 : NE C B := «lemma:inequalitysymmetric» B C h9
  have h15 : NE C A := by
    intro h11
    have h12 : CO B C A := Or.inr (Or.inr (Or.inl h11))
    have h13 : CO A B C := («lemma:collinearorder» B C A h12).2.2.1
    have h14 : NC A B C := h2
    exact nc_co_false h14 h13
  obtain ⟨D, h16⟩ := «lemma:extension» B A C A h6 h15
  have h17 : BE B A D := h16.1
  have h18 : NE A D := («lemma:betweennotequal» B A D h17).1
  have h19 : NE D A := «lemma:inequalitysymmetric» A D h18
  have h20 : NE B D := («lemma:betweennotequal» B A D h17).2.2
  have h21 : NE D B := «lemma:inequalitysymmetric» B D h20
  have h22 : EE A D C A := h16.2
  have h23 : EE A D A C := («lemma:congruenceflip» A D C A h22).2.2
  have h31 : NC A D C := by
    have hf : (CO A D C) → False := by
      intro h24
      have h25 : CO B A D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h17))))
      have h26 : CO D A B := («lemma:collinearorder» B A D h25).2.2.2.2
      have h27 : CO D A C := («lemma:collinearorder» A D C h24).1
      have h28 : NE A D := («lemma:betweennotequal» B A D h17).1
      have h29 : NE D A := «lemma:inequalitysymmetric» A D h28
      have h30 : CO A B C := «lemma:collinear4» D A B C h26 h27 h29
      exact nc_co_false h2 h30
    exact nc_of_not_co hf
  have h34 : NE D C := by
    intro h32
    have h33 : CO A D C := Or.inr (Or.inr (Or.inl h32))
    exact nc_co_false h31 h33
  have h35 : TR A D C := h31
  have h36 : IS A D C := ⟨h35, h23⟩
  have h37 : EA A D C A C D := «proposition:05» A D C h36
  have h40 : NC A C D := by
    have hf : (CO A C D) → False := by
      intro h38
      have h39 : CO A D C := («lemma:collinearorder» A C D h38).2.2.2.1
      exact nc_co_false h31 h39
    exact nc_of_not_co hf
  have h41 : EA A C D D C A := «lemma:ABCequalsCBA» A C D h40
  have h42 : EA A D C D C A := «lemma:equalanglestransitive» A D C A C D D C A h37 h41
  have h43 : D = D := «cn:equalityreflexive» D
  have h44 : B = B := «cn:equalityreflexive» B
  have h45 : C = C := «cn:equalityreflexive» C
  have h48 : NE C D := by
    intro h46
    have h47 : CO A C D := Or.inr (Or.inr (Or.inl h46))
    exact nc_co_false h40 h47
  have h49 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl h43)) h48
  have h50 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl h44)) h10
  have h51 : BE D A B := «axiom:betweennesssymmetry» B A D h17
  have h52 : AO A D C D C B := ⟨D, A, B, h51, h49, h50, h42⟩
  have h53 : RA D A B := «lemma:ray4» D B A (Or.inr (Or.inr (h51))) h19
  have h54 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl h45)) h34
  have h55 : RA D B B := «lemma:ray4» D B B (Or.inr (Or.inl h44)) h21
  have h56 : EE D B D B := «cn:congruencereflexive» D B
  have h57 : EE D C D C := «cn:congruencereflexive» D C
  have h58 : EE B C B C := «cn:congruencereflexive» B C
  have h59 : NC A D C := h31
  have h60 : EA A D C B D C := ⟨B, C, B, C, h53, h54, h55, h54, h56, h57, h58, h59⟩
  have h61 : EA B D C A D C := «lemma:equalanglessymmetric» A D C B D C h60
  have h62 : AO B D C D C B := «lemma:angleorderrespectscongruence2» A D C D C B B D C h52 h61
  have h71 : NC B C D := by
    have hf : (CO B C D) → False := by
      intro h63
      have h64 : CO B A D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h17))))
      have h65 : CO D B A := («lemma:collinearorder» B A D h64).2.2.1
      have h66 : CO D B C := («lemma:collinearorder» B C D h63).2.2.1
      have h67 : NE B D := («lemma:betweennotequal» B A D h17).2.2
      have h68 : NE D B := «lemma:inequalitysymmetric» B D h67
      have h69 : CO B A C := «lemma:collinear4» D B A C h65 h66 h68
      have h70 : CO A B C := («lemma:collinearorder» B A C h69).1
      exact nc_co_false h2 h70
    exact nc_of_not_co hf
  have h74 : NC C D B := by
    have hf : (CO C D B) → False := by
      intro h72
      have h73 : CO B C D := («lemma:collinearorder» C D B h72).2.2.1
      exact nc_co_false h71 h73
    exact nc_of_not_co hf
  have h75 : EA C D B B D C := «lemma:ABCequalsCBA» C D B h74
  have h76 : EA B C D D C B := «lemma:ABCequalsCBA» B C D h71
  have h77 : AO C D B D C B := «lemma:angleorderrespectscongruence2» B D C D C B C D B h62 h75
  have h78 : AO C D B B C D := «lemma:angleorderrespectscongruence» C D B D C B B C D h77 h76
  have h79 : TR B C D := h71
  have h80 : AO C D B B C D := h78
  have h81 : LT B C B D := «proposition:19» B C D h79 h80
  have h82 : BE B A D := h16.1
  have h83 : LT B C B D := h81
  have h84 : EE A D A C := h23
  have h85 : TG B A A C B C := ⟨D, h82, h84, h83⟩
  exact h85

end Euclid
