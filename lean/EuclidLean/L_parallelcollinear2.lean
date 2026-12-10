import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:parallelcollinear2» (A B c d C : 𝕄) (h1 : TP A B c d) (h2 : BE c C d) :
    TP A B C d := by
  have h3 : (NE A B) ∧ (NE c d) ∧ (¬(ME A B c d)) ∧ (SS c d A B) := h1
  have h4 : NE A B := h3.1
  have h5 : NE c d := h3.2.1
  have h6 : SS c d A B := h3.2.2.2
  obtain ⟨q, p, r, h7⟩ := id h6
  have h8 : CO A B p := h7.1
  have h9 : CO A B r := h7.2.1
  have h10 : BE c p q := h7.2.2.1
  have h11 : BE d r q := h7.2.2.2.1
  have h12 : NE C d := («lemma:betweennotequal» c C d h2).1
  have h13 : BE q r d := «axiom:betweennesssymmetry» d r q h11
  have h14 : BE d C c := «axiom:betweennesssymmetry» c C d h2
  have h15 : BE q p c := «axiom:betweennesssymmetry» c p q h10
  have h16 : CO q p c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
  have h26 : NE p r := by
    intro h17
    have h18 : CO q r d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))
    have h19 : CO q p c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
    have h20 : CO q p d := by subst h17; exact h18
    have h21 : NE q p := («lemma:betweennotequal» q p c h15).2.1
    have h22 : CO p c d := «lemma:collinear4» q p c d h19 h20 h21
    have h23 : CO c d p := («lemma:collinearorder» p c d h22).2.1
    have h24 : ME A B c d := ⟨p, h4, h5, h8, h23⟩
    have h25 : ¬(ME A B c d) := h3.2.2.1
    exact h25 h24
  have h27 : NC A B c := h7.2.2.2.2.1
  have h28 : NC A B d := h7.2.2.2.2.2
  have h29 : NC p r c := «lemma:NChelper» A B c p r h27 h8 h9 h26
  have h30 : NC p r d := «lemma:NChelper» A B d p r h28 h8 h9 h26
  have h31 : NC r d p := («lemma:NCorder» p r d h30).2.1
  have h32 : CO q r d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))
  have h33 : CO r d q := («lemma:collinearorder» q r d h32).2.1
  have h34 : d = d := «cn:equalityreflexive» d
  have h35 : CO r d d := Or.inr (Or.inr (Or.inl h34))
  have h36 : NE q d := («lemma:betweennotequal» q r d h13).2.2
  have h37 : NC q d p := «lemma:NChelper» r d p q d h31 h33 h35 h36
  have h38 : NC q p d := («lemma:NCorder» q d p h37).2.2.2.1
  have h43 : NE c p := by
    intro h39
    have h40 : p = c := «lemma:equalitysymmetric» c p h39
    have h41 : CO p r c := Or.inr (Or.inl h40)
    have h42 : NC p r c := h29
    exact nc_co_false h42 h41
  have h44 : CO q p c := h16
  have h45 : p = p := «cn:equalityreflexive» p
  have h46 : CO q p p := Or.inr (Or.inr (Or.inl h45))
  have h47 : NC c p d := «lemma:NChelper» q p d c p h38 h44 h46 h43
  have h48 : CO c p q := («lemma:collinearorder» q p c h44).2.2.2.2
  have h49 : c = c := «cn:equalityreflexive» c
  have h50 : CO c p c := Or.inr (Or.inl h49)
  have h51 : NE q c := («lemma:betweennotequal» q p c h15).2.2
  have h52 : NC q c d := «lemma:NChelper» c p d q c h47 h48 h50 h51
  have h53 : BE q p c := «axiom:betweennesssymmetry» c p q h10
  obtain ⟨E, h54⟩ := «postulate:Pasch-inner» q p c d C h53 h14 h52
  have h55 : BE d E p := h54.2
  have h56 : BE p E d := «axiom:betweennesssymmetry» d E p h55
  have h57 : BE q r d := «axiom:betweennesssymmetry» d r q h11
  have h58 : NC q d p := h37
  obtain ⟨F, h59⟩ := «postulate:Pasch-inner» q r d p E h57 h56 h58
  have h60 : BE p F r := h59.2
  have h61 : CO p r F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h60)))))
  have h62 : CO B r p := «lemma:collinear4» A B r p h9 h8 h4
  have h63 : CO B A p := («lemma:collinearorder» A B p h8).1
  have h64 : NE B A := «lemma:inequalitysymmetric» A B h4
  have h65 : CO B p r := («lemma:collinearorder» B r p h62).2.2.2.1
  have h66 : CO B p A := («lemma:collinearorder» A B p h8).2.1
  have h74 : NC A B C := by
    have hf : (CO A B C) → False := by
      intro h67
      have h68 : CO c C d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      have h69 : CO c d C := («lemma:collinearorder» c C d h68).2.2.2.1
      have h70 : NE c d := h3.2.1
      have h71 : NE A B := h3.1
      have h72 : ME A B c d := ⟨C, h71, h70, h67, h69⟩
      have h73 : ¬(ME A B c d) := h3.2.2.1
      exact h73 h72
    exact nc_of_not_co hf
  have h75 : BE q E C := h54.1
  have h76 : BE q F E := h59.1
  have h77 : BE q F C := «lemma:3.6b» q F E C h76 h75
  have h78 : BE C F q := «axiom:betweennesssymmetry» q F C h77
  have h79 : BE d r q := h7.2.2.2.1
  have h114 : SS C d A B := by
    have hf : (¬(SS C d A B)) → False := by
      intro h80
      have h103 : B = p := by
        have hf : (NE B p) → False := by
          intro h81
          have h82 : CO p r A := «lemma:collinear4» B p r A h65 h66 h81
          have h83 : CO A p r := («lemma:collinearorder» p r A h82).2.2.1
          have h84 : CO A p B := («lemma:collinearorder» B A p h63).2.1
          have h85 : BE d r q := h7.2.2.2.1
          have h86 : CO A B r := h7.2.1
          have h91 : A = p := by
            have hf : (NE A p) → False := by
              intro h87
              have h88 : CO p r B := «lemma:collinear4» A p r B h83 h84 h87
              have h89 : CO A B F := «lemma:collinear5» p r A B F h26 h82 h88 h61
              have h90 : SS C d A B := ⟨q, F, r, h89, h86, h78, h85, h74, h28⟩
              exact h80 h90
            exact Classical.byContradiction hf
          have h92 : CO A r F := by subst h91; exact h61
          have h93 : CO r A F := («lemma:collinearorder» A r F h92).1
          have h94 : CO r A B := («lemma:collinearorder» A B r h86).2.2.1
          have h99 : NE r A := by
            intro h95
            have h96 : r = p := by subst h91; exact h95
            have h97 : NE p r := («lemma:betweennotequal» p F r h60).2.2
            have h98 : NE r p := «lemma:inequalitysymmetric» p r h97
            exact h98 h96
          have h100 : CO A F B := «lemma:collinear4» r A F B h93 h94 h99
          have h101 : CO A B F := («lemma:collinearorder» A F B h100).2.2.2.1
          have h102 : SS C d A B := ⟨q, F, r, h101, h86, h78, h85, h74, h28⟩
          exact h80 h102
        exact Classical.byContradiction hf
      have h104 : NE A p := by subst h103; exact h4
      have h105 : A = A := «cn:equalityreflexive» A
      have h106 : CO B A A := Or.inr (Or.inr (Or.inl h105))
      have h107 : CO B A p := («lemma:collinearorder» A B p h8).1
      have h108 : CO B A r := («lemma:collinearorder» A B r h9).1
      have h109 : CO A p r := «lemma:collinear5» B A A p r h64 h106 h107 h108
      have h110 : CO p r B := («lemma:collinearorder» B p r h65).2.1
      have h111 : CO p r A := («lemma:collinearorder» A p r h109).2.1
      have h112 : CO A B F := «lemma:collinear5» p r A B F h26 h111 h110 h61
      have h113 : SS C d A B := ⟨q, F, r, h112, h9, h78, h79, h74, h28⟩
      exact h80 h113
    exact Classical.byContradiction hf
  have h126 : ¬(ME A B C d) := by
    intro h115
    obtain ⟨R, h116⟩ := id h115
    have h117 : CO A B R := h116.2.2.1
    have h118 : CO C d R := h116.2.2.2
    have h119 : CO c C d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
    have h120 : CO C d c := («lemma:collinearorder» c C d h119).2.1
    have h121 : NE C d := («lemma:betweennotequal» c C d h2).1
    have h122 : CO d c R := «lemma:collinear4» C d c R h120 h118 h121
    have h123 : CO c d R := («lemma:collinearorder» d c R h122).1
    have h124 : ME A B c d := ⟨R, h4, h5, h117, h123⟩
    have h125 : ¬(ME A B c d) := h3.2.2.1
    exact h125 h124
  have h127 : (NE A B) ∧ (NE C d) ∧ (¬(ME A B C d)) ∧ (SS C d A B) := ⟨h4, h12, h126, h114⟩
  have h128 : TP A B C d := ⟨h4, h12, h126, h114⟩
  exact h128

end Euclid
