import EuclidLean.Basic
import EuclidLean.L_TGflip
import EuclidLean.L_TGsymmetric
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_ray4
import EuclidLean.Prop20
import EuclidLean.Prop22

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:23» (A B D C E : 𝕄) (h1 : NE A B) (h2 : NC D C E) :
    ∃ X Y, (RA A B Y) ∧ (EA X A Y D C E) := by
  have h5 : NC E C D := by
    have hf : (CO E C D) → False := by
      intro h3
      have h4 : CO D C E := («lemma:collinearorder» E C D h3).2.2.2.2
      exact nc_co_false h2 h4
    exact nc_of_not_co hf
  have h8 : NC C E D := by
    have hf : (CO C E D) → False := by
      intro h6
      have h7 : CO D C E := («lemma:collinearorder» C E D h6).2.2.1
      exact nc_co_false h2 h7
    exact nc_of_not_co hf
  have h9 : TR D C E := h2
  have h10 : TR C E D := h8
  have h11 : TR E C D := h5
  have h12 : TG C D D E C E := «proposition:20» D C E h9
  have h13 : TG C E E D C D := «proposition:20» E C D h11
  have h14 : TG E C C D E D := «proposition:20» C E D h10
  have h15 : TG C D E C E D := «lemma:TGsymmetric» E C C D E D h14
  have h16 : TG C D D E E C := («lemma:TGflip» C D D E C E h12).2
  have h17 : TG D E C D E C := «lemma:TGsymmetric» C D D E E C h16
  have h18 : TG E D C D E C := («lemma:TGflip» D E C D E C h17).1
  have h19 : TG C D E D E C := «lemma:TGsymmetric» E D C D E C h18
  have h20 : TG E C E D C D := («lemma:TGflip» C E E D C D h13).1
  obtain ⟨G, F, h21⟩ := «proposition:22» C D E C E D A B h15 h19 h20 h1
  have h22 : EE A G E C := h21.1
  have h23 : EE A G C E := («lemma:congruenceflip» A G E C h22).2.2
  have h24 : EE A F C D := h21.2.1
  have h25 : EE G F E D := h21.2.2.1
  have h26 : EE F G D E := («lemma:congruenceflip» G F E D h25).1
  have h27 : RA A B G := h21.2.2.2.1
  have h28 : TR A G F := h21.2.2.2.2
  have h29 : E = E := «cn:equalityreflexive» E
  have h30 : D = D := «cn:equalityreflexive» D
  have h31 : F = F := «cn:equalityreflexive» F
  have h32 : G = G := «cn:equalityreflexive» G
  have h35 : NE C E := by
    intro h33
    have h34 : CO D C E := Or.inr (Or.inr (Or.inl h33))
    exact nc_co_false h2 h34
  have h39 : NE C D := by
    intro h36
    have h37 : CO C D E := Or.inl h36
    have h38 : CO D C E := («lemma:collinearorder» C D E h37).1
    exact nc_co_false h2 h38
  have h40 : RA C E E := «lemma:ray4» C E E (Or.inr (Or.inl h29)) h35
  have h41 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl h30)) h39
  have h45 : NC F A G := by
    have hf : (CO F A G) → False := by
      intro h42
      have h43 : CO A G F := («lemma:collinearorder» F A G h42).2.1
      have h44 : NC A G F := h28
      exact nc_co_false h44 h43
    exact nc_of_not_co hf
  have h49 : NE A F := by
    intro h46
    have h47 : CO A F G := Or.inl h46
    have h48 : CO F A G := («lemma:collinearorder» A F G h47).1
    exact nc_co_false h45 h48
  have h50 : RA A F F := «lemma:ray4» A F F (Or.inr (Or.inl h31)) h49
  have h54 : NE A G := by
    intro h51
    have h52 : CO A G F := Or.inl h51
    have h53 : CO F A G := («lemma:collinearorder» A G F h52).2.2.1
    exact nc_co_false h45 h53
  have h55 : RA A G G := «lemma:ray4» A G G (Or.inr (Or.inl h32)) h54
  have h56 : EA F A G D C E := ⟨F, G, D, E, h50, h55, h41, h40, h24, h23, h26, h45⟩
  have h57 : (RA A B G) ∧ (EA F A G D C E) := ⟨h27, h56⟩
  exact ⟨F, G, h57⟩

end Euclid
