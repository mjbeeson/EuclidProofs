import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_6b
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_layoff
import EuclidAuto.L_layoffunique
import EuclidAuto.L_ray1
import EuclidAuto.L_ray4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:lessthantransitive» (A B C D E F : 𝕄) (h1 : LT A B C D) (h2 : LT C D E F) :
    LT A B E F := by
  obtain ⟨G, h3⟩ := id h1
  obtain ⟨H, h6⟩ := id h2
  obtain ⟨K, h11⟩ := «lemma:layoff» E H C G (by bk) (by bk)
  have h14 : EE E K A B := «lemma:congruencetransitive» E K C G A B (by bk) (by bk)
  have h15 : (BE E K H) ∨ (H = K) ∨ (BE E H K) := «lemma:ray1» E H K (by bk)
  have h53 : BE E K H := by
    rcases h15 with h17 | h19 | h32
    · exact h17
    · have h21 : EE C G E H := by have hr := (show EE C G E K by bk); subst h19; exact hr
      have h23 : EE C G C D := «lemma:congruencetransitive» C G E H C D h21 (by bk)
      have h24 : RA C G D := «lemma:ray4» C D G (Or.inr (Or.inr ((show BE C G D by bk)))) (by bk)
      have h26 : RA C G G := «lemma:ray4» C G G (Or.inr (Or.inl (show G = G by bk))) (by bk)
      have h30 : BE E K H := by
        have hf : (¬(BE E K H)) → False := by
          intro h27
          have h28 : G = D := «lemma:layoffunique» C G G D h26 h24 h23
          exact (show NE G D by bk) h28
        exact Classical.byContradiction hf
      exact h30
    · obtain ⟨J, h36⟩ := «lemma:extension» C D H K (by bk) (by bk)
      have h38 : RA C D J := «lemma:ray4» C J D (Or.inr (Or.inr ((show BE C D J by bk)))) (by bk)
      have h39 : RA C D G := «lemma:ray4» C G D (Or.inl (show BE C G D by bk)) (by bk)
      have h42 : EE C J E K := «cn:sumofparts» C D E H J K (by bk) (by bk) (by bk) h32
      have h43 : EE C J C G := «lemma:congruencetransitive» C J E K C G h42 (by bk)
      have h44 : J = G := «lemma:layoffunique» C D J G h38 h39 h43
      have h47 : BE G D J := «lemma:3.6a» C G D J (by bk) (by bk)
      have h51 : BE E K H := by
        have hf : (¬(BE E K H)) → False := by
          intro h48
          exact (show NE J G by bk) h44
        exact Classical.byContradiction hf
      exact h51
  have h55 : BE E K F := «lemma:3.6b» E K H F h53 (by bk)
  have h56 : LT A B E F := ⟨K, h55, h14⟩
  exact h56

end Euclid
