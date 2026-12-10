import EuclidAuto.Basic
import EuclidAuto.L_betweennesspreserved
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_doublereverse
import EuclidAuto.L_extension
import EuclidAuto.L_pointreflectionisometry
import EuclidAuto.L_rightangleNC
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rightreflection» (A B C E a b c : 𝕄) (h1 : RR A B C) (h2 : MI A E a) (h3 : MI B E b) (h4 : MI C E c) :
    RR a b c := by
  obtain ⟨D, h5⟩ := id h1
  have h10 : NC A B C := «lemma:rightangleNC» A B C h1
  have h13 : EE A B a b := «lemma:pointreflectionisometry» A E a B b h2 h3 (by bk)
  have h14 : EE A C a c := «lemma:pointreflectionisometry» A E a C c h2 h4 (by bk)
  have h15 : EE B C b c := «lemma:pointreflectionisometry» B E b C c h3 h4 (by bk)
  have h75 : RR a b c := by
    have hor : (D = E) ∨ (NE D E) := Classical.byCases (fun h : D = E => Or.inl h) (fun h => Or.inr h)
    rcases hor with h17 | h44
    · have h18 : EE B E E b := h3.2
      have h19 : EE C E E c := h4.2
      have h22 : EE A E E a := h2.2
      have h23 : EE A D D a := by subst h17; exact h22
      have h25 : EE B E E b := h3.2
      have h26 : EE B D D b := by subst h17; exact h18
      have h29 : BE a b D := «lemma:betweennesspreserved» A B a b D D (by bk) (by bk) (by bk) (by bk)
      have h32 : EE a b D B := «lemma:congruencetransitive» a b A B D B (by bk) (by bk)
      have h33 : EE a b D b := «lemma:congruencetransitive» a b D B D b h32 (by bk)
      have h36 : EE a c D C := «lemma:congruencetransitive» a c A C D C (by bk) (by bk)
      have h37 : EE C E E c := h4.2
      have h38 : EE C D D c := by subst h17; exact h19
      have h40 : EE a c D c := «lemma:congruencetransitive» a c D C D c h36 (by bk)
      have h41 : NE b c := «axiom:nocollapse» B C b c (by bk) h15
      have h42 : RR a b c := ⟨D, h29, h33, h40, h41⟩
      exact h42
    · obtain ⟨d, h45⟩ := «lemma:extension» D E D E h44 h44
      have h48 : EE E D d E := («lemma:doublereverse» E d D E (by bk)).1
      have h50 : MI D E d := ⟨(show BE D E d by bk), (show EE D E E d by bk)⟩
      have h52 : EE B D b d := «lemma:pointreflectionisometry» B E b D d h3 h50 (by bk)
      have h54 : NE D C := «axiom:nocollapse» A C D C (by bk) (by bk)
      have h55 : EE D C d c := «lemma:pointreflectionisometry» D E d C c h50 h4 h54
      have h57 : EE a c D C := «lemma:congruencetransitive» a c A C D C (by bk) (by bk)
      have h58 : EE a c d c := «lemma:congruencetransitive» a c D C d c h57 h55
      have h59 : NE b c := «axiom:nocollapse» B C b c (by bk) h15
      have h63 : EE A D a d := «lemma:pointreflectionisometry» A E a D d h2 h50 (by bk)
      have h65 : BE a b d := «lemma:betweennesspreserved» A B a b D d (by bk) h63 (by bk) (by bk)
      have h68 : EE a b D B := «lemma:congruencetransitive» a b A B D B (by bk) (by bk)
      have h70 : EE a b d b := «lemma:congruencetransitive» a b D B d b h68 (by bk)
      have h73 : RR a b c := ⟨d, h65, h70, (show EE a c d c by bk), (show NE b c by bk)⟩
      exact h73
  exact h75

end Euclid
