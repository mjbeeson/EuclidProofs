import EuclidAuto.Basic
import EuclidAuto.L_3_5b
import EuclidAuto.L_3_6b
import EuclidAuto.L_NChelper
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearbetween
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_extension
import EuclidAuto.L_parallelNC
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_planeseparation
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:crisscross» (A C B D : 𝕄) (h1 : PR A C B D) (h2 : ¬(CR A B C D)) :
    CR A D B C := by
  have h4 : TP B D A C := «lemma:paralleldef2B» B D A C (by bk)
  have h5 : SS A C B D := h4.2.2.2
  have h6 : NC A C B := («lemma:parallelNC» A C B D h1).1
  obtain ⟨E, h8⟩ := «lemma:extension» A B A B (by bk) (by bk)
  have h11 : CO B D B := Or.inr (Or.inl (show B = B by bk))
  have h12 : NC A B D := («lemma:parallelNC» A C B D h1).2.1
  have h15 : OS A B D E := ⟨B, (show BE A B E by bk), h11, (show NC B D A by bk)⟩
  have h16 : OS C B D E := «lemma:planeseparation» C A B D E (by bk) h15
  obtain ⟨F, h17⟩ := id h16
  have h22 : NC A B D := («lemma:parallelNC» A C B D h1).2.1
  have h24 : NC A C D := («lemma:parallelNC» A C B D h1).2.2.2
  have h28 : NC A C B := («lemma:parallelNC» A C B D h1).1
  have h31 : (B = D) ∨ (B = F) ∨ (D = F) ∨ (BE D B F) ∨ (BE B D F) ∨ (BE B F D) := (show CO B D F by bk)
  have h205 : CR A D B C := by
    rcases h31 with h33 | h38 | h53 | h71 | h115 | h155
    · have h36 : CR A D B C := by
        have hf : (¬(CR A D B C)) → False := by
          intro h34
          exact (show NE B D by bk) h33
        exact Classical.byContradiction hf
      exact h36
    · have h51 : CR A D B C := by
        have hf : (¬(CR A D B C)) → False := by
          intro h39
          have h40 : CO C F E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C F E by bk)))))
          have h43 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B E by bk)))))
          have h46 : CO E B C := by have hr := (show CO E F C by bk); subst h38; exact hr
          have h48 : CO B A C := «lemma:collinear4» E B A C (by bk) h46 (by bk)
          have h50 : NC A C B := («lemma:parallelNC» A C B D h1).1
          exact nc_co_false h50 (show CO A C B by bk)
        exact Classical.byContradiction hf
      exact h51
    · have h54 : NC A C B := («lemma:parallelNC» A C B D h1).1
      have h55 : NC A C F := by subst h53; exact h24
      have h57 : CO C F E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C F E by bk)))))
      have h59 : CO C F C := Or.inr (Or.inl (show C = C by bk))
      have h61 : NC C E A := «lemma:NChelper» C F A C E (by bk) h59 h57 (by bk)
      obtain ⟨M, h63⟩ := «postulate:Pasch-inner» A B E C F (by bk) (by bk) (by bk)
      have h66 : BE A M D := by have hr := (show BE A M F by bk); subst h53; exact hr
      have h69 : CR A D B C := ⟨M, h66, (show BE B M C by bk)⟩
      exact h69
    · have h113 : CR A D B C := by
        have hf : (¬(CR A D B C)) → False := by
          intro h72
          have h76 : CO D B D := Or.inr (Or.inl (show D = D by bk))
          have h79 : NC D F C := «lemma:NChelper» D B C D F (by bk) h76 (by bk) (by bk)
          have h81 : CO C F E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C F E by bk)))))
          have h83 : CO C F C := Or.inr (Or.inl (show C = C by bk))
          have h85 : NC C E D := «lemma:NChelper» C F D C E (by bk) h83 h81 (by bk)
          obtain ⟨M, h88⟩ := «postulate:Pasch-outer» D B F E C h71 (by bk) (by bk)
          have h93 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B E by bk)))))
          have h94 : CO E B M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E B M by bk)))))
          have h98 : CO B M A := «lemma:collinear4» E B M A h94 (by bk) (by bk)
          obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h101'⟩ := (show PR C A B D by bk)
          have h101 : ¬(ME C A B D) := h101'.2.2.2.2.2.2.2.2.1
          have h103 : CO C A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
          have h105 : CO B B D := Or.inl (show B = B by bk)
          have h109 : BE A M B := «lemma:collinearbetween» C A A B B D M h103 h105 (by bk) (by bk) (by bk) (by bk) h101 (by bk) (by bk)
          have h111 : CR A B C D := ⟨M, h109, (show BE C M D by bk)⟩
          exact (show ¬(CR A B C D) by bk) h111
        exact Classical.byContradiction hf
      exact h113
    · have h117 : NC A C B := («lemma:parallelNC» A C B D h1).1
      have h119 : CO A B A := Or.inr (Or.inl (show A = A by bk))
      have h120 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B E by bk)))))
      have h123 : NC A E C := «lemma:NChelper» A B C A E (by bk) h119 h120 (by bk)
      have h126 : CO A E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
      have h128 : NC B E C := «lemma:NChelper» A E C B E h123 (by bk) h126 (by bk)
      obtain ⟨J, h130⟩ := «postulate:Pasch-outer» B D F C E h115 (by bk) (by bk)
      have h133 : BE A J E := «lemma:3.5b» A B E J (by bk) (by bk)
      have h134 : NC A C B := («lemma:parallelNC» A C B D h1).1
      have h136 : CO A J E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h133))))
      have h141 : CO A B J := «lemma:collinear4» E A B J (by bk) (by bk) (by bk)
      have h143 : NC A J C := «lemma:NChelper» A B C A J (by bk) h119 h141 (by bk)
      have h146 : BE A B J := «axiom:innertransitivity» A B E J (by bk) (by bk)
      obtain ⟨M, h148⟩ := «postulate:Pasch-inner» A B J C D h146 (by bk) h143
      have h153 : CR A D B C := ⟨M, (show BE A M D by bk), (show BE B M C by bk)⟩
      exact h153
    · have h158 : NC A B D := («lemma:parallelNC» A C B D h1).2.1
      have h159 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B E by bk)))))
      have h161 : CO A B A := Or.inr (Or.inl (show A = A by bk))
      have h163 : NC A E D := «lemma:NChelper» A B D A E h158 h161 h159 (by bk)
      obtain ⟨Q, h165⟩ := «postulate:Pasch-outer» D F B E A (by bk) (by bk) (by bk)
      have h169 : CO E F Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E F Q by bk)))))
      have h170 : CO E F C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E F C by bk)))))
      have h173 : CO F Q C := «lemma:collinear4» E F Q C h169 h170 (by bk)
      have h177 : CO B F D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h155))))
      have h180 : PR A C F D := «lemma:collinearparallel» A C B D F (by bk) (by bk) (by bk)
      obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h181'⟩ := id h180
      have h181 : ¬(ME A C F D) := h181'.2.2.2.2.2.2.2.2.1
      have h184 : CO A C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
      have h185 : CO F F D := Or.inl (show F = F by bk)
      have h189 : BE C Q F := «lemma:collinearbetween» A C C F F D Q h184 h185 (by bk) (by bk) (by bk) (by bk) h181 (by bk) (by bk)
      have h190 : NC A C B := («lemma:parallelNC» A C B D (by bk)).1
      have h192 : CO A B A := Or.inr (Or.inl (show A = A by bk))
      have h193 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B E by bk)))))
      have h195 : NC A E C := «lemma:NChelper» A B C A E (by bk) h192 h193 (by bk)
      have h197 : BE C Q E := «lemma:3.6b» C Q F E h189 (by bk)
      obtain ⟨M, h198⟩ := «postulate:Pasch-inner» A B E C Q (by bk) h197 h195
      have h201 : BE A M D := «lemma:3.6b» A M Q D (by bk) (by bk)
      have h203 : CR A D B C := ⟨M, h201, (show BE B M C by bk)⟩
      exact h203
  exact h205

end Euclid
