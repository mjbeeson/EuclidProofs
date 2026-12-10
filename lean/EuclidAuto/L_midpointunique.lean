import EuclidAuto.Basic
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_partnotequalwhole
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:midpointunique» (A B C D : 𝕄) (h1 : MI A B C) (h2 : MI A D C) :
    B = D := by
  have h3 : (BE A B C) ∧ (EE A B B C) := h1
  have h4 : (BE A D C) ∧ (EE A D D C) := h2
  have h28 : ¬(BE C D B) := by
    intro h10
    have h12 : BE A B D := «axiom:innertransitivity» A B C D (by bk) (by bk)
    have h13 : LT A B A D := ⟨B, h12, (show EE A B A B by bk)⟩
    have h15 : LT A B C D := «lemma:lessthancongruence» A B A D C D h13 (by bk)
    have h18 : LT C D C B := ⟨D, (show BE C D B by bk), (show EE C D C D by bk)⟩
    have h19 : LT A B C B := «lemma:lessthantransitive» A B C D C B h15 h18
    have h20 : EE C B B C := «cn:equalityreverse» C B
    have h21 : LT A B B C := «lemma:lessthancongruence» A B C B B C h19 h20
    have h23 : LT A B A B := «lemma:lessthancongruence» A B B C A B h21 (by bk)
    obtain ⟨E, h24⟩ := id h23
    have h27 : ¬(EE A E A B) := «lemma:partnotequalwhole» A E B (by bk)
    exact h27 (show EE A E A B by bk)
  have h50 : ¬(BE C B D) := by
    intro h30
    have h32 : BE A D B := «axiom:innertransitivity» A D C B (by bk) (by bk)
    have h34 : LT A D A B := ⟨D, h32, (show EE A D A D by bk)⟩
    have h37 : LT A D C B := «lemma:lessthancongruence» A D A B C B h34 (by bk)
    have h40 : LT C B C D := ⟨B, (show BE C B D by bk), (show EE C B C B by bk)⟩
    have h41 : LT A D C D := «lemma:lessthantransitive» A D C B C D h37 h40
    have h45 : LT A D A D := «lemma:lessthancongruence» A D C D A D (by bk) (by bk)
    obtain ⟨F, h46⟩ := id h45
    have h49 : ¬(EE A F A D) := «lemma:partnotequalwhole» A F D (by bk)
    exact h49 (show EE A F A D by bk)
  have h53 : B = D := «axiom:connectivity» C B A D (by bk) (by bk) h50 h28
  exact h53

end Euclid
