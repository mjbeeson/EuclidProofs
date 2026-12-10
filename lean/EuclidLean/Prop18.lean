import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_angleordertransitive
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.Prop03
import EuclidLean.Prop05
import EuclidLean.Prop16

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:18» (A B C : 𝕄) (h1 : TR A B C) (h2 : LT A B A C) :
    AO B C A A B C := by
  have h3 : NC A B C := h1
  have h6 : NE A B := by
    intro h4
    have h5 : CO A B C := Or.inl h4
    exact nc_co_false h3 h5
  have h7 : NE B A := «lemma:inequalitysymmetric» A B h6
  have h10 : NE A C := by
    intro h8
    have h9 : CO A B C := Or.inr (Or.inl h8)
    exact nc_co_false h3 h9
  have h11 : NE C A := «lemma:inequalitysymmetric» A C h10
  have h12 : EE A C A C := «cn:congruencereflexive» A C
  obtain ⟨D, h13⟩ := «proposition:03» A B A C A C h2 h12
  have h14 : BE A D C := h13.1
  have h22 : NC B C D := by
    have hf : (CO B C D) → False := by
      intro h15
      have h16 : CO D C B := («lemma:collinearorder» B C D h15).2.2.2.2
      have h17 : CO A D C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
      have h18 : CO D C A := («lemma:collinearorder» A D C h17).2.1
      have h19 : NE D C := («lemma:betweennotequal» A D C h14).1
      have h20 : CO C B A := «lemma:collinear4» D C B A h16 h18 h19
      have h21 : CO A B C := («lemma:collinearorder» C B A h20).2.2.2.2
      exact nc_co_false h3 h21
    exact nc_of_not_co hf
  have h23 : TR B C D := h22
  have h24 : BE C D A := «axiom:betweennesssymmetry» A D C h14
  have h25 : AO D C B B D A := («proposition:16» B C D A h23 h24).2
  have h28 : NE B C := by
    intro h26
    have h27 : CO B C D := Or.inl h26
    exact nc_co_false h22 h27
  have h29 : NE C B := «lemma:inequalitysymmetric» B C h28
  have h38 : NC A D B := by
    have hf : (CO A D B) → False := by
      intro h30
      have h31 : CO A D C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
      have h32 : CO D A C := («lemma:collinearorder» A D C h31).1
      have h33 : CO D A B := («lemma:collinearorder» A D B h30).1
      have h34 : NE A D := («lemma:betweennotequal» A D C h14).2.1
      have h35 : NE D A := «lemma:inequalitysymmetric» A D h34
      have h36 : CO A C B := «lemma:collinear4» D A C B h32 h33 h35
      have h37 : CO A B C := («lemma:collinearorder» A C B h36).2.2.2.1
      exact nc_co_false h3 h37
    exact nc_of_not_co hf
  have h39 : TR A D B := h38
  have h40 : EE A D A B := h13.2
  have h41 : IS A D B := ⟨h39, h40⟩
  have h42 : EA A D B A B D := «proposition:05» A D B h41
  have h43 : RA C A D := «lemma:ray4» C D A (Or.inl h24) h11
  have h44 : B = B := «cn:equalityreflexive» B
  have h45 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl h44)) h29
  have h48 : NC A C B := by
    have hf : (CO A C B) → False := by
      intro h46
      have h47 : CO A B C := («lemma:collinearorder» A C B h46).2.2.2.1
      exact nc_co_false h3 h47
    exact nc_of_not_co hf
  have h49 : EA A C B A C B := «lemma:equalanglesreflexive» A C B h48
  have h50 : EA A C B D C B := «lemma:equalangleshelper» A C B A C B D B h49 h43 h45
  have h51 : AO A C B B D A := «lemma:angleorderrespectscongruence2» D C B B D A A C B h25 h50
  have h52 : EA A D B B D A := «lemma:ABCequalsCBA» A D B h38
  have h53 : AO A C B A D B := «lemma:angleorderrespectscongruence» A C B B D A A D B h51 h52
  have h54 : EA A D B A B D := h42
  have h55 : EA A B D A D B := «lemma:equalanglessymmetric» A D B A B D h54
  have h56 : AO A C B A B D := «lemma:angleorderrespectscongruence» A C B A D B A B D h53 h55
  have h59 : NC B C A := by
    have hf : (CO B C A) → False := by
      intro h57
      have h58 : CO A B C := («lemma:collinearorder» B C A h57).2.2.1
      exact nc_co_false h3 h58
    exact nc_of_not_co hf
  have h60 : EA B C A A C B := «lemma:ABCequalsCBA» B C A h59
  have h61 : AO B C A A B D := «lemma:angleorderrespectscongruence2» A C B A B D B C A h56 h60
  have h62 : C = C := «cn:equalityreflexive» C
  have h63 : A = A := «cn:equalityreflexive» A
  have h64 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h62)) h28
  have h65 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h63)) h7
  have h66 : BE A D C := h13.1
  have h69 : NC A B D := by
    have hf : (CO A B D) → False := by
      intro h67
      have h68 : CO A D B := («lemma:collinearorder» A B D h67).2.2.2.1
      exact nc_co_false h38 h68
    exact nc_of_not_co hf
  have h70 : EA A B D A B D := «lemma:equalanglesreflexive» A B D h69
  have h71 : AO A B D A B C := ⟨A, D, C, h66, h65, h64, h70⟩
  have h72 : AO B C A A B C := «lemma:angleordertransitive» B C A A B D A B C h61 h71
  exact h72

end Euclid
