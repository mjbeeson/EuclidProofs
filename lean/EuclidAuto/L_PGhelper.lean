import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_extension
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_parallelNC
import EuclidAuto.L_planeseparation
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:PGhelper» (E Q S F : 𝕄) (h1 : PR E Q S F) (h2 : OS S E F Q) :
    ∃ Y, (BE E Y F) ∧ (BE S Y Q) := by
  obtain ⟨Y, h3⟩ := id h2
  have h7 : NC E Q S := («lemma:parallelNC» E Q S F h1).1
  have h8 : NC Q S F := («lemma:parallelNC» E Q S F h1).2.2.1
  have h54 : ¬(BE Y E F) := by
    intro h10
    obtain ⟨R, h12⟩ := «postulate:Pasch-outer» F E Y S Q (by bk) (by bk) (by bk)
    have h15 : CO S E R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE S E R by bk)))))
    have h17 : CO Q F R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE Q R F by bk))))))
    have h19 : CO E Q E := Or.inr (Or.inl (show E = E by bk))
    have h20 : OS S E Q R := ⟨E, (show BE S E R by bk), h19, h7⟩
    have h21 : NC E Q F := («lemma:parallelNC» E Q S F h1).2.2.2
    obtain ⟨W, h24⟩ := «lemma:extension» F Q E Q (by bk) (by bk)
    have h26 : BE R Q W := «lemma:3.6a» F R Q W (by bk) (by bk)
    have h37 : NC E Q R := by
      have hf : (CO E Q R) → False := by
        intro h27
        have h34 : CO Q R Q := Or.inr (Or.inl (show Q = Q by bk))
        have h35 : CO F E Q := «lemma:collinear5» Q R F E Q (by bk) (by bk) (by bk) h34
        exact nc_co_false h21 (show CO E Q F by bk)
      exact nc_of_not_co hf
    have h39 : CO E Q Q := Or.inr (Or.inr (Or.inl (show Q = Q by bk)))
    have h40 : SS R F E Q := ⟨W, Q, Q, h39, h39, h26, (show BE F Q W by bk), h37, h21⟩
    have h42 : OS R E Q S := «lemma:oppositesidesymmetric» S E Q R h20
    have h43 : OS F E Q S := «lemma:planeseparation» F R E Q S (by bk) h42
    have h44 : OS S E Q F := «lemma:oppositesidesymmetric» F E Q S h43
    obtain ⟨T, h45⟩ := id h44
    have h49 : CO S F T := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE S T F by bk))))))
    have h50 : ME E Q S F := ⟨T, (show NE E Q by bk), (show NE S F by bk), (show CO E Q T by bk), h49⟩
    have h52 : PR E Q T F := «lemma:collinearparallel» E Q S F T h1 h49 (by bk)
    have h53 : NC E Q T := («lemma:parallelNC» E Q T F h52).1
    exact nc_co_false h53 (show CO E Q T by bk)
  have h66 : ¬(BE E F Y) := by
    intro h55
    obtain ⟨R, h57⟩ := «postulate:Pasch-outer» E F Y S Q h55 (by bk) (by bk)
    have h60 : CO E Q R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE E R Q by bk))))))
    have h61 : CO S F R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE S F R by bk)))))
    have h64 : PR E Q R F := «lemma:collinearparallel» E Q S F R h1 h61 (by bk)
    have h65 : NC E Q R := («lemma:parallelNC» E Q R F h64).1
    exact nc_co_false h65 h60
  have h71 : NE Y E := by
    intro h67
    have h68 : BE S E Q := by have hr := (show BE S Y Q by bk); subst h67; exact hr
    have h69 : CO S E Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h68))))
    exact nc_co_false (show NC S E Q by bk) h69
  have h76 : NE Y F := by
    intro h72
    have h73 : BE S F Q := by have hr := (show BE S Y Q by bk); subst h72; exact hr
    have h74 : CO S F Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h73))))
    exact nc_co_false (show NC S F Q by bk) h74
  have h77 : NC E Q F := («lemma:parallelNC» E Q S F h1).2.2.2
  have h81 : (E = F) ∨ (E = Y) ∨ (F = Y) ∨ (BE F E Y) ∨ (BE E F Y) ∨ (BE E Y F) := (show CO E F Y by bk)
  have h111 : BE E Y F := by
    rcases h81 with h83 | h88 | h93 | h98 | h104 | h109
    · have h86 : BE E Y F := by
        have hf : (¬(BE E Y F)) → False := by
          intro h84
          exact (show NE E F by bk) h83
        exact Classical.byContradiction hf
      exact h86
    · have h91 : BE E Y F := by
        have hf : (¬(BE E Y F)) → False := by
          intro h89
          exact (show NE E Y by bk) h88
        exact Classical.byContradiction hf
      exact h91
    · have h96 : BE E Y F := by
        have hf : (¬(BE E Y F)) → False := by
          intro h94
          exact (show NE F Y by bk) h93
        exact Classical.byContradiction hf
      exact h96
    · have h102 : BE E Y F := by
        have hf : (¬(BE E Y F)) → False := by
          intro h99
          exact (show ¬(BE Y E F) by bk) (show BE Y E F by bk)
        exact Classical.byContradiction hf
      exact h102
    · have h107 : BE E Y F := by
        have hf : (¬(BE E Y F)) → False := by
          intro h105
          exact (show ¬(BE E F Y) by bk) h104
        exact Classical.byContradiction hf
      exact h107
    · exact h109
  exact ⟨Y, (show (BE E Y F) ∧ (BE S Y Q) by bk)⟩

end Euclid
