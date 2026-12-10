import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_betweennesspreserved
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_notperp
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_pointreflectionisometry
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_rightreverse
import EuclidAuto.Prop10
import EuclidAuto.Prop12
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:11B» (A C B P : 𝕄) (h1 : BE A C B) (h2 : NC A B P) :
    ∃ X, (RR A C X) ∧ (OS X A B P) := by
  obtain ⟨M, h3⟩ := «lemma:notperp» A C B P h1 h2
  obtain ⟨Q, h6⟩ := «proposition:12» A B M (by bk) (by bk)
  obtain ⟨E, h7⟩ := id h6
  have h14 : NE M Q := by
    intro h10
    have h12 : CO A B M := by have hr := (show CO A B Q by bk); subst h10; exact hr
    exact nc_co_false (show NC A B M by bk) h12
  have h16 : CO A B C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h1)))))
  have h28 : NE C Q := by
    intro h21
    have h22 : RR E C M := by have hr := (show RR E Q M by bk); subst h21; exact hr
    have h23 : CO A E C := «lemma:collinear4» B A E C (by bk) (by bk) (by bk)
    have h26 : RR A C M := «lemma:collinearright» E C M A h22 (by bk) (by bk)
    exact (show ¬(RR A C M) by bk) h26
  have h32 : CO C Q E := «lemma:collinear5» A B C Q E (by bk) (by bk) (by bk) (by bk)
  have h34 : RR C Q M := «lemma:collinearright» E Q M C (by bk) (by bk) h28
  obtain ⟨G, h36⟩ := «proposition:10» Q C (by bk)
  have h55 : NE M G := by
    intro h39
    have h40 : BE Q M C := by have hr := (show BE Q G C by bk); subst h39; exact hr
    have h41 : CO Q M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h40))))
    have h44 : CO B Q C := «lemma:collinear4» A B Q C (by bk) (by bk) (by bk)
    have h48 : CO C M B := «lemma:collinear4» Q C M B (by bk) (by bk) (by bk)
    have h52 : CO B M A := «lemma:collinear4» C B M A (by bk) (by bk) (by bk)
    exact nc_co_false (show NC A B M by bk) (show CO A B M by bk)
  obtain ⟨H, h56⟩ := «lemma:extension» M G M G h55 h55
  have h60 : MI M G H := ⟨(show BE M G H by bk), (show EE M G G H by bk)⟩
  have h62 : MI Q G C := ⟨(show BE Q G C by bk), (show EE Q G G C by bk)⟩
  have h63 : CO Q G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE Q G C by bk)))))
  have h67 : RR G Q M := «lemma:collinearright» C Q M G h34 (by bk) (by bk)
  obtain ⟨J, h70⟩ := «lemma:extension» M Q M Q h14 h14
  have h74 : RR M Q G := «lemma:8.2» G Q M h67
  have h75 : EE M G J G := «lemma:rightreverse» M Q G J h74 (by bk) (by bk)
  have h79 : RR J Q G := ⟨M, (show BE J Q M by bk), (show EE J Q M Q by bk), (show EE J G M G by bk), (show NE Q G by bk)⟩
  have h83 : NE J G := by
    intro h80
    have h81 : CO J Q G := Or.inr (Or.inl h80)
    have h82 : NC J Q G := «lemma:rightangleNC» J Q G h79
    exact nc_co_false h82 h81
  obtain ⟨K, h84⟩ := «lemma:extension» J G J G h83 h83
  have h88 : MI J G K := ⟨(show BE J G K by bk), (show EE J G G K by bk)⟩
  have h89 : EE M Q H C := «lemma:pointreflectionisometry» M G H Q C (by bk) (by bk) h14
  have h93 : EE Q J C K := «lemma:pointreflectionisometry» Q G C J K (by bk) h88 (by bk)
  have h94 : EE M J H K := «lemma:pointreflectionisometry» M G H J K (by bk) h88 (by bk)
  have h95 : BE H C K := «lemma:betweennesspreserved» M Q H C J K h89 h94 h93 (by bk)
  have h99 : EE H G J G := «lemma:congruencetransitive» H G G M J G (by bk) (by bk)
  have h101 : EE H G G K := «lemma:congruencetransitive» H G J G G K h99 (by bk)
  have h107 : EE H C Q J := «lemma:congruencetransitive» H C M Q Q J (by bk) (by bk)
  have h109 : EE H C C K := «lemma:congruencetransitive» H C Q J C K h107 (by bk)
  have h114 : RR H C G := ⟨K, (show BE H C K by bk), (show EE H C K C by bk), (show EE H G K G by bk), (show NE C G by bk)⟩
  have h115 : RR G C H := «lemma:8.2» H C G h114
  have h119 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h120 : CO Q C A := «lemma:collinear5» A B Q C A (by bk) (by bk) (by bk) h119
  have h122 : CO C A G := «lemma:collinear4» Q C A G h120 (by bk) (by bk)
  have h126 : RR A C H := «lemma:collinearright» G C H A (by bk) (by bk) (by bk)
  have h129 : CO A G B := «lemma:collinear4» C A G B h122 (by bk) (by bk)
  have h133 : OS M A B H := ⟨G, (show BE M G H by bk), (show CO A B G by bk), (show NC A B M by bk)⟩
  have h134 : OS P A B H := «lemma:planeseparation» P M A B H (by bk) h133
  have h135 : OS H A B P := «lemma:oppositesidesymmetric» P A B H h134
  exact ⟨H, (show (RR A C H) ∧ (OS H A B P) by bk)⟩

end Euclid
