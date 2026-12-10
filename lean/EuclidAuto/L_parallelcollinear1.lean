import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearbetween
import EuclidAuto.L_extension
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:parallelcollinear1» (A B c d C : 𝕄) (h1 : TP A B c d) (h2 : BE C c d) :
    TP A B C d := by
  have h6 : (NE A B) ∧ (NE c d) ∧ (¬(ME A B c d)) ∧ (SS c d A B) := h1
  obtain ⟨q, p, r, h10⟩ := (show SS c d A B by bk)
  have h18 : CO C c d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  have h32 : NE p r := by
    intro h23
    have h24 : CO q r d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE q r d by bk)))))
    have h25 : CO q p c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE q p c by bk)))))
    have h26 : CO q p d := by subst h23; exact h24
    have h28 : CO p c d := «lemma:collinear4» q p c d h25 h26 (by bk)
    have h30 : ME A B c d := ⟨p, (show NE A B by bk), (show NE c d by bk), (show CO A B p by bk), (show CO c d p by bk)⟩
    exact (show ¬(ME A B c d) by bk) h30
  have h33 : CO q p c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE q p c by bk)))))
  have h94 : NC q d C := by
    have hf : (CO q d C) → False := by
      intro h34
      have h35 : CO d c C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE d c C by bk)))))
      have h39 : CO d c q := «lemma:collinear4» C d c q (by bk) (by bk) (by bk)
      have h44 : CO q d p := «lemma:collinear4» c q d p (by bk) (by bk) (by bk)
      have h45 : CO q r d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE q r d by bk)))))
      have h48 : CO d p r := «lemma:collinear4» q d p r h44 (by bk) (by bk)
      have h51 : CO B p r := «lemma:collinear4» A B p r (by bk) (by bk) (by bk)
      have h56 : CO A p r := «lemma:collinear4» B A p r (by bk) (by bk) (by bk)
      have h82 : B = p := by
        have hf : (NE B p) → False := by
          intro h57
          have h58 : CO p r A := «lemma:collinear4» B p r A h51 (by bk) h57
          have h60 : CO r A d := «lemma:collinear4» p r A d h58 (by bk) h32
          have h66 : r = A := by
            have hf : (NE r A) → False := by
              intro h62
              have h63 : CO A d B := «lemma:collinear4» r A d B h60 (by bk) h62
              exact nc_co_false (show NC A B d by bk) (show CO A B d by bk)
            exact Classical.byContradiction hf
          have h67 : CO p A d := by have hr := (show CO p r d by bk); subst h66; exact hr
          have h72 : p = A := by
            have hf : (NE p A) → False := by
              intro h69
              have h70 : CO A d B := «lemma:collinear4» p A d B h67 (by bk) h69
              exact nc_co_false (show NC A B d by bk) (show CO A B d by bk)
            exact Classical.byContradiction hf
          have h73 : r = p := «cn:equalitytransitive» r A p h66 h72
          have h76 : CO q p d := by subst h73; exact h45
          have h78 : CO p c d := «lemma:collinear4» q p c d (by bk) h76 (by bk)
          have h80 : ME A B c d := ⟨p, (show NE A B by bk), (show NE c d by bk), (show CO A B p by bk), (show CO c d p by bk)⟩
          exact (show ¬(ME A B c d) by bk) h80
        exact Classical.byContradiction hf
      have h84 : CO d B r := by subst h82; exact h48
      have h90 : r = B := by
        have hf : (NE r B) → False := by
          intro h87
          have h88 : CO B d A := «lemma:collinear4» r B d A (by bk) (by bk) h87
          exact nc_co_false (show NC A B d by bk) (show CO A B d by bk)
        exact Classical.byContradiction hf
      have h92 : p = r := «cn:equalitytransitive» p B r (by bk) h90
      exact (show NE p r by bk) h92
    exact nc_of_not_co hf
  obtain ⟨E, h95⟩ := «postulate:Pasch-inner» q r d C c (by bk) h2 h94
  have h97 : CO q E c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE q E c by bk)))))
  have h101 : CO c p E := «lemma:collinear4» q c p E (by bk) (by bk) (by bk)
  obtain ⟨J, h103⟩ := «lemma:extension» r p r p (by bk) (by bk)
  have h106 : CO J p r := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE J p r by bk)))))
  have h113 : CO B p r := «lemma:collinear4» A B p r (by bk) (by bk) (by bk)
  have h117 : CO A p r := «lemma:collinear4» B A p r (by bk) (by bk) (by bk)
  have h146 : ¬(ME C d J r) := by
    intro h120
    obtain ⟨K, h121⟩ := id h120
    have h126 : CO C c d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
    have h130 : CO d c K := «lemma:collinear4» C d c K (by bk) (by bk) (by bk)
    have h135 : CO J p K := «lemma:collinear4» r J p K (by bk) (by bk) (by bk)
    have h139 : CO p K r := «lemma:collinear4» J p K r h135 (by bk) (by bk)
    have h143 : CO A B K := «lemma:collinear5» p r A B K (by bk) (by bk) (by bk) (by bk)
    have h144 : ME A B c d := ⟨K, (show NE A B by bk), (show NE c d by bk), h143, (show CO c d K by bk)⟩
    exact (show ¬(ME A B c d) by bk) h144
  have h147 : BE c E p := «lemma:collinearbetween» C c d J p r E h18 h106 (by bk) (by bk) (by bk) (by bk) h146 (by bk) h101
  have h149 : BE q p E := «axiom:innertransitivity» q p c E (by bk) (by bk)
  have h151 : NC p r c := «lemma:NChelper» A B c p r (by bk) (by bk) (by bk) (by bk)
  have h153 : CO q p c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE q p c by bk)))))
  have h156 : CO p c c := Or.inr (Or.inr (Or.inl (show c = c by bk)))
  have h158 : NC q c r := «lemma:NChelper» p c r q c (by bk) (by bk) h156 (by bk)
  have h166 : CO q r d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE q r d by bk)))))
  have h168 : CO d q q := Or.inr (Or.inr (Or.inl (show q = q by bk)))
  have h175 : NE r C := by
    intro h169
    have h172 : CO A B C := by have hr := (show CO A B r by bk); subst h169; exact hr
    have h173 : ME A B c d := ⟨C, (show NE A B by bk), (show NE c d by bk), h172, (show CO c d C by bk)⟩
    exact (show ¬(ME A B c d) by bk) h173
  have h179 : NE r q := by
    intro h176
    have h177 : CO r q c := Or.inl h176
    exact nc_co_false (show NC q r c by bk) (show CO q r c by bk)
  have h180 : NC r q C := «lemma:NChelper» d q C r q (by bk) (by bk) h168 h179
  obtain ⟨F, h184⟩ := «postulate:Pasch-outer» q p E r C (by bk) (by bk) (by bk)
  have h188 : CO r p F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE r p F by bk)))))
  have h191 : CO A B F := «lemma:collinear5» r p A B F (by bk) (by bk) (by bk) h188
  have h193 : CO q F C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE q F C by bk)))))
  have h196 : CO q C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h198 : NC F C r := «lemma:NChelper» q C r F C (by bk) (by bk) h196 (by bk)
  have h205 : CO r A F := «lemma:collinear4» p r A F (by bk) (by bk) (by bk)
  have h212 : CO r B F := «lemma:collinear4» p r B F (by bk) (by bk) (by bk)
  have h214 : NC A B C := «lemma:NChelper» F r C A B (by bk) (by bk) (by bk) (by bk)
  have h215 : SS C d A B := ⟨q, F, r, h191, (show CO A B r by bk), (show BE C F q by bk), (show BE d r q by bk), h214, (show NC A B d by bk)⟩
  have h227 : ¬(ME A B C d) := by
    intro h216
    obtain ⟨K, h217⟩ := id h216
    have h223 : CO d c K := «lemma:collinear4» C d c K (by bk) (by bk) (by bk)
    have h225 : ME A B c d := ⟨K, (show NE A B by bk), (show NE c d by bk), (show CO A B K by bk), (show CO c d K by bk)⟩
    exact (show ¬(ME A B c d) by bk) h225
  have h229 : TP A B C d := ⟨(show NE A B by bk), (show NE C d by bk), h227, h215⟩
  exact h229

end Euclid
