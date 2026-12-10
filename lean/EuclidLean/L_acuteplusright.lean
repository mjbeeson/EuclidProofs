import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_Euclid4
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_angleorderNC
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angletrichotomy
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rightangleNC
import EuclidLean.Prop12
import EuclidLean.Prop16
import EuclidLean.Prop17

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:acuteplusright» (A B C D E F : 𝕄) (h1 : AC A B C) (h2 : RR D E F) :
    ∃ X Y Z, AS A B C D E F X Y Z := by
  obtain ⟨G, H, J, h3⟩ := id h1
  have h4 : RR G H J := h3.1
  have h5 : AO A B C G H J := h3.2
  have h6 : (NC A B C) ∧ (NC G H J) := «lemma:angleorderNC» A B C G H J h5
  have h7 : NC A B C := h6.1
  have h8 : NE B C := («lemma:NCdistinct» A B C h7).2.1
  have h9 : NE C B := («lemma:NCdistinct» A B C h7).2.2.2.2.1
  have h10 : NC B C A := («lemma:NCorder» A B C h7).2.1
  obtain ⟨M, h11⟩ := «proposition:12» B C A h8 h10
  obtain ⟨U, h12⟩ := id h11
  have h13 : CO B C M := h12.2.1
  have h14 : CO B C U := h12.2.2.1
  have h15 : RR U M A := h12.2.2.2
  have h16 : NC U M A := «lemma:rightangleNC» U M A h15
  have h28 : NE B M := by
    intro h17
    have h18 : RR U B A := by subst h17; exact h15
    have h19 : NC U B A := «lemma:rightangleNC» U B A h18
    have h20 : NE U B := («lemma:NCdistinct» U B A h19).1
    have h21 : CO C B U := («lemma:collinearorder» B C U h14).1
    have h22 : CO U B C := («lemma:collinearorder» B C U h14).2.2.1
    have h23 : RR C B A := «lemma:collinearright» U B A C h18 h22 h9
    have h24 : RR A B C := «lemma:8.2» C B A h23
    have h25 : EA A B C G H J := «lemma:Euclid4» A B C G H J h24 h4
    have h26 : AO A B C A B C := «lemma:angleorderrespectscongruence» A B C G H J A B C h5 h25
    have h27 : ¬(AO A B C A B C) := «lemma:angletrichotomy» A B C A B C h26
    exact h27 h26
  have h29 : NE M B := «lemma:inequalitysymmetric» B M h28
  have h30 : CO C B M := («lemma:collinearorder» B C M h13).1
  have h31 : CO C B U := («lemma:collinearorder» B C U h14).1
  have h32 : CO B M U := «lemma:collinear4» C B M U h30 h31 h9
  have h33 : CO U M B := («lemma:collinearorder» B M U h32).2.2.2.2
  have h34 : RR B M A := «lemma:collinearright» U M A B h15 h33 h28
  have h35 : RR A M B := «lemma:8.2» B M A h34
  have h36 : CO B M C := («lemma:collinearorder» C B M h30).2.1
  have h37 : EA B M A G H J := «lemma:Euclid4» B M A G H J h34 h4
  have h38 : AO A B C B M A := «lemma:angleorderrespectscongruence» A B C G H J B M A h5 h37
  have h39 : NC A M B := «lemma:rightangleNC» A M B h35
  have h40 : NC B M A := («lemma:NCorder» A M B h39).2.2.2.2
  have h41 : TR A M B := h39
  have h42 : TR B M A := h40
  have h52 : ¬(BE M B C) := by
    intro h43
    have h44 : RA M B C := «lemma:ray4» M C B (Or.inr (Or.inr (h43))) h29
    have h45 : A = A := «cn:equalityreflexive» A
    have h46 : NE M A := («lemma:NCdistinct» B M A h40).2.1
    have h47 : RA M A A := «lemma:ray4» M A A (Or.inr (Or.inl h45)) h46
    have h48 : EA A M B A M B := «lemma:equalanglesreflexive» A M B h39
    have h49 : EA A M B A M C := «lemma:equalangleshelper» A M B A M B A C h48 h47 h44
    have h50 : AO B M A A B C := («proposition:16» A M B C h41 h43).2
    have h51 : ¬(AO A B C B M A) := «lemma:angletrichotomy» B M A A B C h50
    exact h51 h38
  have h53 : (B = M) ∨ (B = C) ∨ (M = C) ∨ (BE M B C) ∨ (BE B M C) ∨ (BE B C M) := h36
  have h54 : (M = C) ∨ (BE B M C) ∨ (BE B C M) := Or.elim h53 (fun h => False.elim (h28 h)) (fun h => Or.elim h (fun h => False.elim (h8 h)) (fun h => Or.elim h (fun h => Or.inl h) (fun h => Or.elim h (fun h => False.elim (h52 h)) (fun h => Or.elim h (fun h => Or.inr (Or.inl h)) (fun h => (fun h => Or.inr (Or.inr (h))) h)))))
  have h66 : RA B M C := by
    rcases h54 with h56 | h60 | h63
    · have h57 : C = M := «lemma:equalitysymmetric» M C h56
      have h58 : RA B M C := «lemma:ray4» B C M (Or.inr (Or.inl h57)) h28
      exact h58
    · have h61 : RA B M C := «lemma:ray4» B C M (Or.inr (Or.inr (h60))) h28
      exact h61
    · have h64 : RA B M C := «lemma:ray4» B C M (Or.inl h63) h28
      exact h64
  have h67 : RA B C M := «lemma:ray5» B M C h66
  have h68 : A = A := «cn:equalityreflexive» A
  have h69 : NE B A := («lemma:NCdistinct» B M A h40).2.2.1
  have h70 : (BE B A A) ∨ (A = A) ∨ (BE B A A) := Or.inr (Or.inl h68)
  have h71 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h68)) h69
  have h72 : EA A B C A B C := «lemma:equalanglesreflexive» A B C h7
  have h73 : EA A B C A B M := «lemma:equalangleshelper» A B C A B C A M h72 h71 h67
  have h74 : NC A B M := («lemma:NCorder» B M A h40).2.2.1
  have h75 : TR A B M := h74
  obtain ⟨X, Y, Z, h76⟩ := «proposition:17» A B M h75
  obtain ⟨K, h77⟩ := id h76
  have h78 : EA A B M X Y K := h77.1
  have h79 : EA B M A K Y Z := h77.2.1
  have h80 : BE X K Z := h77.2.2
  have h81 : EA A B C X Y K := «lemma:equalanglestransitive» A B C A B M X Y K h73 h78
  have h82 : EA D E F B M A := «lemma:Euclid4» D E F B M A h2 h34
  have h83 : EA D E F K Y Z := «lemma:equalanglestransitive» D E F B M A K Y Z h82 h79
  have h84 : AS A B C D E F X Y Z := ⟨K, h81, h83, h80⟩
  exact ⟨X, Y, Z, h84⟩

end Euclid
