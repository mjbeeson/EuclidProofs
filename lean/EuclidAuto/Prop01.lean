import EuclidAuto.Basic
import EuclidAuto.L_congruenceflip
import EuclidAuto.L_congruencesymmetric
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_inequalitysymmetric
import EuclidAuto.L_localextension
import EuclidAuto.L_partnotequalwhole

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:01» (A B : 𝕄) (h1 : NE A B) :
    ∃ X, (EL A B X) ∧ (TR A B X) := by
  obtain ⟨J, h2⟩ := «postulate:Euclid3» A B h1
  have h3 : NE B A := «lemma:inequalitysymmetric» A B h1
  obtain ⟨K, h4⟩ := «postulate:Euclid3» B A h3
  obtain ⟨D, h5⟩ := «lemma:localextension» B A B h3 h1
  have h6 : BE B A D := h5.1
  have h7 : EE A D A B := h5.2
  have h8 : EE A D B A := («lemma:congruenceflip» A D A B h7).2.2
  have h9 : EE B A B A := «cn:congruencereflexive» B A
  have h10 : OC D K := ⟨A, B, B, A, h4, h6, h9⟩
  have h11 : B = B := «cn:equalityreflexive» B
  have h12 : IC B K := ⟨B, B, A, h4, Or.inl h11⟩
  have h13 : EE A B A B := «cn:congruencereflexive» A B
  have h14 : ON B J := ⟨A, B, A, h2, h13, h1⟩
  have h15 : ON D J := ⟨A, B, A, h2, h7, h1⟩
  have h16 : A = A := «cn:equalityreflexive» A
  have h17 : IC A J := ⟨A, A, B, h2, Or.inl h16⟩
  obtain ⟨C, h18⟩ := «postulate:circle-circle» K B B A B D J A A B h4 h12 h10 h2 h14 h15
  have h19 : ON C J := h18.2
  have h20 : ON C K := h18.1
  have h21 : EE A C A B := «axiom:circle-center-radius» J A A B C h2 h19
  have h22 : EE A B A C := «lemma:congruencesymmetric» A C A B h21
  have h23 : EE B C B A := «axiom:circle-center-radius» K B B A C h4 h20
  have h24 : EE B C A B := («lemma:congruenceflip» B C B A h23).2.2
  have h25 : EE B C A C := «lemma:congruencetransitive» B C A B A C h24 h22
  have h26 : EE A B B C := «lemma:congruencesymmetric» B C A B h24
  have h27 : EE A C C A := «cn:equalityreverse» A C
  have h28 : EE B C C A := «lemma:congruencetransitive» B C A C C A h25 h27
  have h29 : EL A B C := ⟨h26, h28⟩
  have h30 : NE A B := h1
  have h31 : EE A B B C := h26
  have h32 : NE B C := «axiom:nocollapse» A B B C h30 h31
  have h33 : EE B C C A := h28
  have h34 : NE C A := «axiom:nocollapse» B C C A h32 h33
  have h42 : ¬(BE A C B) := by
    intro h35
    have h36 : ¬(EE A C A B) := «lemma:partnotequalwhole» A C B h35
    have h37 : EE A C A B := h21
    have h38 : EE C A A C := «cn:equalityreverse» C A
    have h39 : EE C A A B := «lemma:congruencetransitive» C A A C A B h38 h37
    have h40 : EE A C C A := «cn:equalityreverse» A C
    have h41 : EE A C A B := «lemma:congruencetransitive» A C C A A B h40 h39
    exact h36 h41
  have h48 : ¬(BE A B C) := by
    intro h43
    have h44 : ¬(EE A B A C) := «lemma:partnotequalwhole» A B C h43
    have h45 : EE A B C A := «lemma:congruencetransitive» A B B C C A h31 h33
    have h46 : EE C A A C := «cn:equalityreverse» C A
    have h47 : EE A B A C := «lemma:congruencetransitive» A B C A A C h45 h46
    exact h44 h47
  have h54 : ¬(BE B A C) := by
    intro h49
    have h50 : ¬(EE B A B C) := «lemma:partnotequalwhole» B A C h49
    have h51 : EE A B B C := h26
    have h52 : EE B A A B := «cn:equalityreverse» B A
    have h53 : EE B A B C := «lemma:congruencetransitive» B A A B B C h52 h51
    exact h50 h53
  have h59 : NC A B C := by
    have hf : (CO A B C) → False := by
      intro h55
      have h56 : NE A C := «lemma:inequalitysymmetric» C A h34
      have h57 : (NE A B) ∧ (NE A C) ∧ (NE B C) ∧ (¬(BE B A C)) ∧ (¬(BE A B C)) ∧ (¬(BE A C B)) := ⟨h1, h56, h32, h54, h48, h42⟩
      have h58 : (A = B) ∨ (A = C) ∨ (B = C) ∨ (BE B A C) ∨ (BE A B C) ∨ (BE A C B) := h55
      exact Or.elim h58 (fun h => h57.1 h) (fun h => Or.elim h (fun h => h57.2.1 h) (fun h => Or.elim h (fun h => h57.2.2.1 h) (fun h => Or.elim h (fun h => h57.2.2.2.1 h) (fun h => Or.elim h (fun h => h57.2.2.2.2.1 h) (fun h => (fun h => h57.2.2.2.2.2 h) h)))))
    exact nc_of_not_co hf
  have h60 : TR A B C := h59
  have h61 : (EL A B C) ∧ (TR A B C) := ⟨h29, h60⟩
  exact ⟨C, h61⟩

end Euclid
