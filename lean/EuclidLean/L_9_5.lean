import EuclidLean.Basic
import EuclidLean.L_3_7b
import EuclidLean.L_9_5a
import EuclidLean.L_9_5b
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray1
import EuclidLean.L_rayimpliescollinear

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:9.5» (P A B C R Q : 𝕄) (h1 : OS P A B C) (h2 : RA R Q P) (h3 : CO A B R) :
    OS Q A B C := by
  have h4 : (BE R P Q) ∨ (Q = P) ∨ (BE R Q P) := «lemma:ray1» R Q P h2
  have h112 : OS Q A B C := by
    have hor : (NC C P R) ∨ (CO C P R) := Classical.byCases (fun h : NC C P R => Or.inl h) (fun h => Or.inr (co_of_not_nc h))
    rcases hor with h6 | h29
    · have h27 : OS Q A B C := by
        rcases h4 with h8 | h21 | h24
        · have h18 : NC R Q C := by
            have hf : (CO R Q C) → False := by
              intro h9
              have h10 : CO Q R C := («lemma:collinearorder» R Q C h9).1
              have h11 : CO R Q P := «lemma:rayimpliescollinear» R Q P h2
              have h12 : CO Q R P := («lemma:collinearorder» R Q P h11).1
              have h13 : NE R Q := («lemma:betweennotequal» R P Q h8).2.2
              have h14 : NE Q R := «lemma:inequalitysymmetric» R Q h13
              have h15 : CO R C P := «lemma:collinear4» Q R C P h10 h12 h14
              have h16 : CO C P R := («lemma:collinearorder» R C P h15).2.1
              have h17 : NC C P R := h6
              exact nc_co_false h17 h16
            exact nc_of_not_co hf
          have h19 : OS Q A B C := «lemma:9.5a» P A B C R Q h1 h8 h18 h3
          exact h19
        · have h22 : OS Q A B C := by subst h21; exact h1
          exact h22
        · have h25 : OS Q A B C := «lemma:9.5b» P A B C R Q h1 h24 h6 h3
          exact h25
      exact h27
    · obtain ⟨L, h30⟩ := id h1
      have h31 : BE P L C := h30.1
      have h32 : CO A B L := h30.2.1
      have h33 : NC A B P := h30.2.2
      have h34 : CO P C L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h31)))))
      have h35 : CO C P L := («lemma:collinearorder» P C L h34).1
      have h36 : NE P C := («lemma:betweennotequal» P L C h31).2.2
      have h37 : NE C P := «lemma:inequalitysymmetric» P C h36
      have h38 : CO P L R := «lemma:collinear4» C P L R h35 h29 h37
      have h41 : NE A B := by
        intro h39
        have h40 : CO A B P := Or.inl h39
        exact nc_co_false h33 h40
      have h42 : CO B L R := «lemma:collinear4» A B L R h32 h3 h41
      have h43 : CO L R P := («lemma:collinearorder» P L R h38).2.1
      have h44 : CO L R B := («lemma:collinearorder» B L R h42).2.1
      have h66 : L = R := by
        have hf : (NE L R) → False := by
          intro h45
          have h46 : CO R P B := «lemma:collinear4» L R P B h43 h44 h45
          have h47 : CO R B P := («lemma:collinearorder» R P B h46).2.2.2.1
          have h48 : CO R B A := («lemma:collinearorder» A B R h3).2.2.2.2
          have h53 : R = B := by
            have hf : (NE R B) → False := by
              intro h49
              have h50 : CO B P A := «lemma:collinear4» R B P A h47 h48 h49
              have h51 : CO A B P := («lemma:collinearorder» B P A h50).2.2.1
              have h52 : NC A B P := h30.2.2
              exact nc_co_false h52 h51
            exact Classical.byContradiction hf
          have h54 : NE B A := «lemma:inequalitysymmetric» A B h41
          have h55 : NE R A := by subst h53; exact h54
          have h56 : CO B A R := («lemma:collinearorder» A B R h3).1
          have h57 : CO B A L := («lemma:collinearorder» A B L h32).1
          have h58 : CO A L R := «lemma:collinear4» B A L R h57 h56 h54
          have h59 : CO L R A := («lemma:collinearorder» A L R h58).2.1
          have h60 : CO R P A := «lemma:collinear4» L R P A h43 h59 h45
          have h61 : CO R A P := («lemma:collinearorder» R P A h60).2.2.2.1
          have h62 : CO R A B := («lemma:collinearorder» A B R h3).2.2.1
          have h63 : CO A P B := «lemma:collinear4» R A P B h61 h62 h55
          have h64 : CO A B P := («lemma:collinearorder» A P B h63).2.2.2.1
          have h65 : NC A B P := h30.2.2
          exact nc_co_false h65 h64
        exact Classical.byContradiction hf
      have h67 : BE P R C := by subst h66; exact h31
      have h68 : BE C R P := «axiom:betweennesssymmetry» P R C h67
      have h79 : BE C R Q := by
        rcases h4 with h70 | h73 | h76
        · have h71 : BE C R Q := «lemma:3.7b» C R P Q h68 h70
          exact h71
        · have h74 : BE C R Q := by subst h73; exact h68
          exact h74
        · have h77 : BE C R Q := «axiom:innertransitivity» C R P Q h68 h76
          exact h77
      have h80 : BE Q R C := «axiom:betweennesssymmetry» C R Q h79
      have h108 : NC A B Q := by
        have hf : (CO A B Q) → False := by
          intro h81
          have h82 : CO A B R := h3
          have h83 : CO B Q R := «lemma:collinear4» A B Q R h81 h82 h41
          have h84 : CO R Q P := «lemma:rayimpliescollinear» R Q P h2
          have h85 : CO Q R B := («lemma:collinearorder» B Q R h83).2.1
          have h86 : CO Q R P := («lemma:collinearorder» R Q P h84).1
          have h87 : NE Q R := («lemma:betweennotequal» Q R C h80).2.1
          have h88 : CO R B P := «lemma:collinear4» Q R B P h85 h86 h87
          have h89 : CO R B A := («lemma:collinearorder» A B R h82).2.2.2.2
          have h94 : R = B := by
            have hf : (NE R B) → False := by
              intro h90
              have h91 : CO B P A := «lemma:collinear4» R B P A h88 h89 h90
              have h92 : CO A B P := («lemma:collinearorder» B P A h91).2.2.1
              have h93 : NC A B P := h30.2.2
              exact nc_co_false h93 h92
            exact Classical.byContradiction hf
          have h95 : NE B A := «lemma:inequalitysymmetric» A B h41
          have h96 : NE R A := by subst h94; exact h95
          have h97 : CO B A R := («lemma:collinearorder» A B R h82).1
          have h98 : CO B A Q := («lemma:collinearorder» A B Q h81).1
          have h99 : NE B A := «lemma:inequalitysymmetric» A B h41
          have h100 : CO A Q R := «lemma:collinear4» B A Q R h98 h97 h99
          have h101 : CO Q R A := («lemma:collinearorder» A Q R h100).2.1
          have h102 : CO Q R P := h86
          have h103 : CO R A P := «lemma:collinear4» Q R A P h101 h102 h87
          have h104 : CO R A B := («lemma:collinearorder» A B R h82).2.2.1
          have h105 : CO A P B := «lemma:collinear4» R A P B h103 h104 h96
          have h106 : CO A B P := («lemma:collinearorder» A P B h105).2.2.2.1
          have h107 : NC A B P := h30.2.2
          exact nc_co_false h107 h106
        exact nc_of_not_co hf
      have h109 : (BE Q R C) ∧ (CO A B R) ∧ (NC A B Q) := ⟨h80, h3, h108⟩
      have h110 : OS Q A B C := ⟨R, h80, h3, h108⟩
      exact h110
  exact h112

end Euclid
