import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_7
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearright
import EuclidAuto.L_doublereverse
import EuclidAuto.L_extension
import EuclidAuto.L_ray4
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.Prop10
import EuclidAuto.Prop12
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:notperp» (A C B P : 𝕄) (h1 : BE A C B) (h2 : NC A B P) :
    ∃ X, (NC A B X) ∧ (SS X P A B) ∧ (¬(RR A C X)) := by
  have h9 : NE C P := by
    intro h5
    have h6 : NC A B C := by subst h5; exact h2
    have h7 : CO A C B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    exact nc_co_false h6 (show CO A B C by bk)
  obtain ⟨Q, h10⟩ := «lemma:extension» B C C P (by bk) h9
  have h21 : NE P Q := by
    intro h13
    have h14 : CO B C Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B C Q by bk)))))
    have h15 : CO B C P := by subst h13; exact h14
    have h16 : CO A C B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    have h19 : CO B A P := «lemma:collinear4» C B A P (by bk) (by bk) (by bk)
    exact nc_co_false h2 (show CO A B P by bk)
  obtain ⟨M, h22⟩ := «proposition:10» P Q h21
  have h25 : CO A C B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  have h28 : CO C B Q := Or.inr (Or.inr (Or.inr (Or.inl (show BE B C Q by bk))))
  have h29 : CO B A Q := «lemma:collinear4» C B A Q (by bk) h28 (by bk)
  have h33 : SS P P A B := «lemma:samesidereflexive» A B P (by bk)
  have h36 : RA Q P M := «lemma:ray4» Q M P (Or.inl (show BE Q M P by bk)) (by bk)
  have h38 : SS P M A B := «lemma:sameside2» P P A B Q M h33 (by bk) h36
  have h54 : NC A B M := by
    have hf : (CO A B M) → False := by
      intro h40
      have h42 : CO B M Q := «lemma:collinear4» A B M Q h40 (by bk) (by bk)
      have h43 : CO P M Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P M Q by bk)))))
      have h47 : CO Q P B := «lemma:collinear4» M Q P B (by bk) (by bk) (by bk)
      have h52 : CO B P A := «lemma:collinear4» Q B P A (by bk) (by bk) (by bk)
      exact nc_co_false h2 (show CO A B P by bk)
    exact nc_of_not_co hf
  obtain ⟨R, h55⟩ := «proposition:12» A B M (by bk) h54
  obtain ⟨E, h56⟩ := id h55
  have h59 : RR M R E := «lemma:8.2» E R M (by bk)
  have h118 : ¬(RR A C M) := by
    intro h61
    have h83 : R = C := by
      have hf : (NE R C) → False := by
        intro h62
        have h67 : CO A C R := «lemma:collinear4» B A C R (by bk) (by bk) (by bk)
        have h68 : RR R C M := «lemma:collinearright» A C M R h61 h67 h62
        have h69 : ¬(RR M R C) := «lemma:8.7» R C M h68
        have h71 : RR E R M := «lemma:8.2» M R E (by bk)
        have h74 : CO B C R := «lemma:collinear4» A B C R (by bk) (by bk) (by bk)
        have h75 : CO B C E := «lemma:collinear4» A B C E (by bk) (by bk) (by bk)
        have h78 : CO C R E := «lemma:collinear4» B C R E h74 h75 (by bk)
        have h81 : RR C R M := «lemma:collinearright» E R M C h71 (by bk) (by bk)
        have h82 : RR M R C := «lemma:8.2» C R M h81
        exact h69 h82
      exact Classical.byContradiction hf
    have h87 : NE M C := by
      intro h84
      have h86 : CO A B M := by have hr := (show CO A B C by bk); subst h84; exact hr
      exact nc_co_false h54 h86
    have h90 : EE Q M P M := («lemma:doublereverse» M P M Q (by bk)).1
    have h91 : RR Q M C := ⟨P, (show BE Q M P by bk), h90, (show EE Q C P C by bk), h87⟩
    have h94 : RR E R M := «lemma:8.2» M R E h59
    have h95 : NE Q R := by have hr := (show NE Q C by bk); subst h83; exact hr
    have h99 : CO B E R := «lemma:collinear4» A B E R (by bk) (by bk) (by bk)
    have h100 : CO B E Q := «lemma:collinear4» A B E Q (by bk) (by bk) (by bk)
    have h107 : B = E := by
      have hf : (NE B E) → False := by
        intro h101
        have h102 : CO E R Q := «lemma:collinear4» B E R Q h99 h100 h101
        have h103 : RR Q R M := «lemma:collinearright» E R M Q h94 h102 h95
        have h104 : RR Q C M := by subst h83; exact h103
        have h105 : RR M C Q := «lemma:8.2» Q C M h104
        have h106 : ¬(RR Q M C) := «lemma:8.7» M C Q h105
        exact h106 h91
      exact Classical.byContradiction hf
    have h109 : CO A E R := by have hr := (show CO A B R by bk); subst h107; exact hr
    have h111 : CO A E Q := by have hr := (show CO A B Q by bk); subst h107; exact hr
    have h112 : NE A E := by have hr := (show NE A B by bk); subst h107; exact hr
    have h113 : CO E R Q := «lemma:collinear4» A E R Q h109 h111 h112
    have h114 : RR Q R M := «lemma:collinearright» E R M Q h94 h113 h95
    have h115 : RR Q C M := by subst h83; exact h114
    have h116 : RR M C Q := «lemma:8.2» Q C M h115
    have h117 : ¬(RR Q M C) := «lemma:8.7» M C Q h116
    exact h117 h91
  exact ⟨M, (show (NC A B M) ∧ (SS M P A B) ∧ (¬(RR A C M)) by bk)⟩

end Euclid
