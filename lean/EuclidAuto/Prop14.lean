import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_supplements
import EuclidAuto.Prop04
import EuclidAuto.Prop07
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:14» (A B C D E : 𝕄) (h1 : RT A B C D B E) (h2 : RA B C D) (h3 : OS E D B A) :
    (SU A B C D E) ∧ (BE A B E) := by
  obtain ⟨a, b, e, c, d, h4⟩ := id h1
  have h10 : NC A B C := «lemma:equalanglesNC» a b c A B C (by bk)
  have h12 : NC D B E := «lemma:equalanglesNC» d b e D B E (by bk)
  obtain ⟨T, h14⟩ := «lemma:extension» A B B E (by bk) (by bk)
  have h20 : SU A B C D T := ⟨h2, (show BE A B T by bk)⟩
  have h23 : EA d b e D B T := «lemma:supplements» a b c A B C d e D T (by bk) (by bk) h20
  have h24 : EA D B E D B T := «lemma:equalanglestransitive» D B E d b e D B T (by bk) h23
  have h26 : CO A B T := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B T by bk)))))
  have h30 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h31 : NC T B C := «lemma:NChelper» A B C T B h10 h26 h30 (by bk)
  have h33 : CO B C D := «lemma:rayimpliescollinear» B C D h2
  have h36 : CO C B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h37 : NC D B T := «lemma:NChelper» C B T D B (by bk) (by bk) h36 (by bk)
  have h38 : EE D T D E := («proposition:04» B D B D T E (by bk) (by bk) (by bk)).1
  have h41 : CO D B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h42 : OS A D B E := «lemma:oppositesidesymmetric» E D B A h3
  obtain ⟨m, h43⟩ := id h42
  have h50 : SS T E D B := ⟨A, B, m, h41, (show CO D B m by bk), (show BE T B A by bk), (show BE E m A by bk), h37, (show NC D B E by bk)⟩
  have h53 : T = E := «proposition:07» D B T E (by bk) (by bk) (by bk) h50
  have h54 : BE A B E := by have hr := (show BE A B T by bk); subst h53; exact hr
  have h55 : SU A B C D E := ⟨h2, h54⟩
  exact (show (SU A B C D E) ∧ (BE A B E) by bk)

end Euclid
