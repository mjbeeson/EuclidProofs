import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_NChelper
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:parallelcollinear2» (A B c d C : 𝕄) (h1 : TP A B c d) (h2 : BE c C d) :
    TP A B C d := by
  have h3 : (NE A B) ∧ (NE c d) ∧ (¬(ME A B c d)) ∧ (SS c d A B) := h1
  obtain ⟨q, p, r, h7⟩ := (show SS c d A B by bk)
  have h16 : CO q p c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE q p c by bk)))))
  have h26 : NE p r := by
    intro h17
    have h18 : CO q r d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE q r d by bk)))))
    have h19 : CO q p c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE q p c by bk)))))
    have h20 : CO q p d := by subst h17; exact h18
    have h22 : CO p c d := «lemma:collinear4» q p c d h19 h20 (by bk)
    have h24 : ME A B c d := ⟨p, (show NE A B by bk), (show NE c d by bk), (show CO A B p by bk), (show CO c d p by bk)⟩
    exact (show ¬(ME A B c d) by bk) h24
  have h29 : NC p r c := «lemma:NChelper» A B c p r (by bk) (by bk) (by bk) h26
  have h30 : NC p r d := «lemma:NChelper» A B d p r (by bk) (by bk) (by bk) h26
  have h32 : CO q r d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE q r d by bk)))))
  have h35 : CO r d d := Or.inr (Or.inr (Or.inl (show d = d by bk)))
  have h37 : NC q d p := «lemma:NChelper» r d p q d (by bk) (by bk) h35 (by bk)
  have h43 : NE c p := by
    intro h39
    have h41 : CO p r c := Or.inr (Or.inl (show p = c by bk))
    exact nc_co_false (show NC p r c by bk) h41
  have h46 : CO q p p := Or.inr (Or.inr (Or.inl (show p = p by bk)))
  have h47 : NC c p d := «lemma:NChelper» q p d c p (by bk) (by bk) h46 h43
  have h50 : CO c p c := Or.inr (Or.inl (show c = c by bk))
  have h52 : NC q c d := «lemma:NChelper» c p d q c h47 (by bk) h50 (by bk)
  obtain ⟨E, h54⟩ := «postulate:Pasch-inner» q p c d C (by bk) (by bk) h52
  obtain ⟨F, h59⟩ := «postulate:Pasch-inner» q r d p E (by bk) (by bk) (by bk)
  have h61 : CO p r F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE p F r by bk))))))
  have h62 : CO B r p := «lemma:collinear4» A B r p (by bk) (by bk) (by bk)
  have h74 : NC A B C := by
    have hf : (CO A B C) → False := by
      intro h67
      have h68 : CO c C d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      have h72 : ME A B c d := ⟨C, (show NE A B by bk), (show NE c d by bk), h67, (show CO c d C by bk)⟩
      exact (show ¬(ME A B c d) by bk) h72
    exact nc_of_not_co hf
  have h77 : BE q F C := «lemma:3.6b» q F E C (by bk) (by bk)
  have h114 : SS C d A B := by
    have hf : (¬(SS C d A B)) → False := by
      intro h80
      have h103 : B = p := by
        have hf : (NE B p) → False := by
          intro h81
          have h82 : CO p r A := «lemma:collinear4» B p r A (by bk) (by bk) h81
          have h91 : A = p := by
            have hf : (NE A p) → False := by
              intro h87
              have h88 : CO p r B := «lemma:collinear4» A p r B (by bk) (by bk) h87
              have h89 : CO A B F := «lemma:collinear5» p r A B F h26 h82 h88 h61
              have h90 : SS C d A B := ⟨q, F, r, h89, (show CO A B r by bk), (show BE C F q by bk), (show BE d r q by bk), h74, (show NC A B d by bk)⟩
              exact h80 h90
            exact Classical.byContradiction hf
          have h92 : CO A r F := by subst h91; exact h61
          have h99 : NE r A := by
            intro h95
            have h96 : r = p := by subst h91; exact h95
            exact (show NE r p by bk) h96
          have h100 : CO A F B := «lemma:collinear4» r A F B (by bk) (by bk) h99
          have h102 : SS C d A B := ⟨q, F, r, (show CO A B F by bk), (show CO A B r by bk), (show BE C F q by bk), (show BE d r q by bk), h74, (show NC A B d by bk)⟩
          exact h80 h102
        exact Classical.byContradiction hf
      have h104 : NE A p := by have hr := (show NE A B by bk); subst h103; exact hr
      have h106 : CO B A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
      have h109 : CO A p r := «lemma:collinear5» B A A p r (by bk) h106 (by bk) (by bk)
      have h112 : CO A B F := «lemma:collinear5» p r A B F h26 (by bk) (by bk) h61
      have h113 : SS C d A B := ⟨q, F, r, h112, (show CO A B r by bk), (show BE C F q by bk), (show BE d r q by bk), h74, (show NC A B d by bk)⟩
      exact h80 h113
    exact Classical.byContradiction hf
  have h126 : ¬(ME A B C d) := by
    intro h115
    obtain ⟨R, h116⟩ := id h115
    have h119 : CO c C d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
    have h122 : CO d c R := «lemma:collinear4» C d c R (by bk) (by bk) (by bk)
    have h124 : ME A B c d := ⟨R, (show NE A B by bk), (show NE c d by bk), (show CO A B R by bk), (show CO c d R by bk)⟩
    exact (show ¬(ME A B c d) by bk) h124
  have h128 : TP A B C d := ⟨(show NE A B by bk), (show NE C d by bk), h126, h114⟩
  exact h128

end Euclid
