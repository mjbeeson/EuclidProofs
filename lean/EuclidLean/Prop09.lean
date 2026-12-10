import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_doublereverse
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_ray4
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.Prop10

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:09» (B A C : 𝕄) (h1 : NC B A C) :
    ∃ X, (EA B A X X A C) ∧ (IA B A C X) := by
  have h5 : NE A B := by
    intro h2
    have h3 : B = A := «lemma:equalitysymmetric» A B h2
    have h4 : CO B A C := Or.inl h3
    exact nc_co_false h1 h4
  have h8 : NE A C := by
    intro h6
    have h7 : CO B A C := Or.inr (Or.inr (Or.inl h6))
    exact nc_co_false h1 h7
  obtain ⟨E, h9⟩ := «lemma:layoff» A C A B h8 h5
  have h10 : RA A C E := h9.1
  have h11 : EE A E A B := h9.2
  have h21 : NE B E := by
    intro h12
    have h13 : CO A B E := Or.inr (Or.inr (Or.inl h12))
    have h14 : CO A C E := «lemma:rayimpliescollinear» A C E h10
    have h15 : CO E A B := («lemma:collinearorder» A B E h13).2.2.1
    have h16 : CO E A C := («lemma:collinearorder» A C E h14).2.2.1
    have h17 : NE A E := «lemma:raystrict» A C E h10
    have h18 : NE E A := «lemma:inequalitysymmetric» A E h17
    have h19 : CO A B C := «lemma:collinear4» E A B C h15 h16 h18
    have h20 : CO B A C := («lemma:collinearorder» A B C h19).1
    exact nc_co_false h1 h20
  obtain ⟨F, h22⟩ := «proposition:10» B E h21
  have h23 : BE B F E := h22.1
  have h24 : EE F B F E := h22.2
  have h25 : B = B := «cn:equalityreflexive» B
  have h26 : F = F := «cn:equalityreflexive» F
  have h27 : EE A F A F := «cn:congruencereflexive» A F
  have h28 : EE A B A E := «lemma:congruencesymmetric» A E A B h11
  have h29 : EE E F B F := («lemma:doublereverse» F B F E h24).1
  have h30 : EE B F E F := «lemma:congruencesymmetric» E F B F h29
  have h45 : NC B A F := by
    have hf : (CO B A F) → False := by
      intro h31
      have h32 : CO B F E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23))))
      have h33 : CO F B E := («lemma:collinearorder» B F E h32).1
      have h34 : CO F B A := («lemma:collinearorder» B A F h31).2.2.1
      have h35 : NE B F := («lemma:betweennotequal» B F E h23).2.1
      have h36 : NE F B := «lemma:inequalitysymmetric» B F h35
      have h37 : CO B E A := «lemma:collinear4» F B E A h33 h34 h36
      have h38 : CO A C E := «lemma:rayimpliescollinear» A C E h10
      have h39 : CO E A B := («lemma:collinearorder» B E A h37).2.1
      have h40 : CO E A C := («lemma:collinearorder» A C E h38).2.2.1
      have h41 : NE A E := «lemma:raystrict» A C E h10
      have h42 : NE E A := «lemma:inequalitysymmetric» A E h41
      have h43 : CO A B C := «lemma:collinear4» E A B C h39 h40 h42
      have h44 : CO B A C := («lemma:collinearorder» A B C h43).1
      exact nc_co_false h1 h44
    exact nc_of_not_co hf
  have h46 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h25)) h5
  have h49 : NE A F := by
    intro h47
    have h48 : CO B A F := Or.inr (Or.inr (Or.inl h47))
    exact nc_co_false h45 h48
  have h50 : RA A F F := «lemma:ray4» A F F (Or.inr (Or.inl h26)) h49
  have h51 : RA A C E := h9.1
  have h52 : EA B A F C A F := ⟨B, F, E, F, h46, h50, h51, h50, h28, h27, h30, h45⟩
  have h53 : EA C A F B A F := «lemma:equalanglessymmetric» B A F C A F h52
  obtain ⟨v1_U, v2_V, v3_u, v4_v, h54'⟩ := id h53
  have h54 : NC C A F := h54'.2.2.2.2.2.2.2
  have h55 : EA C A F F A C := «lemma:ABCequalsCBA» C A F h54
  have h56 : EA B A F F A C := «lemma:equalanglestransitive» B A F C A F F A C h52 h55
  have h57 : IA B A C F := ⟨B, E, h46, h51, h23⟩
  have h58 : (EA B A F F A C) ∧ (IA B A C F) := ⟨h56, h57⟩
  exact ⟨F, h58⟩

end Euclid
