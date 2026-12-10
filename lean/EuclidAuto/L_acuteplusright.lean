import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_Euclid4
import EuclidAuto.L_angleorderNC
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearright
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rightangleNC
import EuclidAuto.Prop12
import EuclidAuto.Prop16
import EuclidAuto.Prop17
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:acuteplusright» (A B C D E F : 𝕄) (h1 : AC A B C) (h2 : RR D E F) :
    ∃ X Y Z, AS A B C D E F X Y Z := by
  obtain ⟨G, H, J, h3⟩ := id h1
  have h6 : (NC A B C) ∧ (NC G H J) := «lemma:angleorderNC» A B C G H J (by bk)
  obtain ⟨M, h11⟩ := «proposition:12» B C A (by bk) (by bk)
  obtain ⟨U, h12⟩ := id h11
  have h16 : NC U M A := «lemma:rightangleNC» U M A (by bk)
  have h28 : NE B M := by
    intro h17
    have h18 : RR U B A := by have hr := (show RR U M A by bk); subst h17; exact hr
    have h19 : NC U B A := «lemma:rightangleNC» U B A h18
    have h23 : RR C B A := «lemma:collinearright» U B A C h18 (by bk) (by bk)
    have h24 : RR A B C := «lemma:8.2» C B A h23
    have h25 : EA A B C G H J := «lemma:Euclid4» A B C G H J h24 (by bk)
    have h26 : AO A B C A B C := «lemma:angleorderrespectscongruence» A B C G H J A B C (by bk) h25
    have h27 : ¬(AO A B C A B C) := «lemma:angletrichotomy» A B C A B C h26
    exact h27 h26
  have h32 : CO B M U := «lemma:collinear4» C B M U (by bk) (by bk) (by bk)
  have h34 : RR B M A := «lemma:collinearright» U M A B (by bk) (by bk) h28
  have h35 : RR A M B := «lemma:8.2» B M A h34
  have h37 : EA B M A G H J := «lemma:Euclid4» B M A G H J h34 (by bk)
  have h38 : AO A B C B M A := «lemma:angleorderrespectscongruence» A B C G H J B M A (by bk) h37
  have h39 : NC A M B := «lemma:rightangleNC» A M B h35
  have h41 : TR A M B := h39
  have h42 : TR B M A := (show NC B M A by bk)
  have h52 : ¬(BE M B C) := by
    intro h43
    have h44 : RA M B C := «lemma:ray4» M C B (Or.inr (Or.inr (h43))) (by bk)
    have h47 : RA M A A := «lemma:ray4» M A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
    have h49 : EA A M B A M C := «lemma:equalangleshelper» A M B A M B A C (by bk) h47 h44
    have h50 : AO B M A A B C := («proposition:16» A M B C h41 h43).2
    have h51 : ¬(AO A B C B M A) := «lemma:angletrichotomy» B M A A B C h50
    exact h51 h38
  have h53 : (B = M) ∨ (B = C) ∨ (M = C) ∨ (BE M B C) ∨ (BE B M C) ∨ (BE B C M) := (show CO B M C by bk)
  have h54 : (M = C) ∨ (BE B M C) ∨ (BE B C M) := Or.elim h53 (fun h => False.elim (h28 h)) (fun h => Or.elim h (fun h => False.elim ((show NE B C by bk) h)) (fun h => Or.elim h (fun h => Or.inl h) (fun h => Or.elim h (fun h => False.elim (h52 h)) (fun h => Or.elim h (fun h => Or.inr (Or.inl h)) (fun h => (fun h => Or.inr (Or.inr (h))) h)))))
  have h66 : RA B M C := by
    rcases h54 with h56 | h60 | h63
    · have h58 : RA B M C := «lemma:ray4» B C M (Or.inr (Or.inl (show C = M by bk))) h28
      exact h58
    · have h61 : RA B M C := «lemma:ray4» B C M (Or.inr (Or.inr (h60))) h28
      exact h61
    · have h64 : RA B M C := «lemma:ray4» B C M (Or.inl h63) h28
      exact h64
  have h67 : RA B C M := «lemma:ray5» B M C h66
  have h71 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h73 : EA A B C A B M := «lemma:equalangleshelper» A B C A B C A M (by bk) h71 h67
  have h75 : TR A B M := (show NC A B M by bk)
  obtain ⟨X, Y, Z, h76⟩ := «proposition:17» A B M h75
  obtain ⟨K, h77⟩ := id h76
  have h81 : EA A B C X Y K := «lemma:equalanglestransitive» A B C A B M X Y K h73 (by bk)
  have h82 : EA D E F B M A := «lemma:Euclid4» D E F B M A h2 h34
  have h83 : EA D E F K Y Z := «lemma:equalanglestransitive» D E F B M A K Y Z h82 (by bk)
  have h84 : AS A B C D E F X Y Z := ⟨K, h81, h83, (show BE X K Z by bk)⟩
  exact ⟨X, Y, Z, h84⟩

end Euclid
