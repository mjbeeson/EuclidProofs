import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_7
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_doublereverse
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop10
import EuclidLean.Prop12

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:notperp» (A C B P : 𝕄) (h1 : BE A C B) (h2 : NC A B P) :
    ∃ X, (NC A B X) ∧ (SS X P A B) ∧ (¬(RR A C X)) := by
  have h3 : NE C B := («lemma:betweennotequal» A C B h1).1
  have h4 : NE B C := «lemma:inequalitysymmetric» C B h3
  have h9 : NE C P := by
    intro h5
    have h6 : NC A B C := by subst h5; exact h2
    have h7 : CO A C B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    have h8 : CO A B C := («lemma:collinearorder» A C B h7).2.2.2.1
    exact nc_co_false h6 h8
  obtain ⟨Q, h10⟩ := «lemma:extension» B C C P h4 h9
  have h11 : BE B C Q := h10.1
  have h12 : EE C Q C P := h10.2
  have h21 : NE P Q := by
    intro h13
    have h14 : CO B C Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
    have h15 : CO B C P := by subst h13; exact h14
    have h16 : CO A C B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    have h17 : CO C B A := («lemma:collinearorder» A C B h16).2.1
    have h18 : CO C B P := («lemma:collinearorder» B C P h15).1
    have h19 : CO B A P := «lemma:collinear4» C B A P h17 h18 h3
    have h20 : CO A B P := («lemma:collinearorder» B A P h19).1
    exact nc_co_false h2 h20
  obtain ⟨M, h22⟩ := «proposition:10» P Q h21
  have h23 : BE P M Q := h22.1
  have h24 : EE M P M Q := h22.2
  have h25 : CO A C B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  have h26 : CO C B A := («lemma:collinearorder» A C B h25).2.1
  have h27 : NE C B := («lemma:betweennotequal» A C B h1).1
  have h28 : CO C B Q := Or.inr (Or.inr (Or.inr (Or.inl h11)))
  have h29 : CO B A Q := «lemma:collinear4» C B A Q h26 h28 h27
  have h30 : CO A B Q := («lemma:collinearorder» B A Q h29).1
  have h31 : NE A B := («lemma:betweennotequal» A C B h1).2.2
  have h32 : NC A B P := h2
  have h33 : SS P P A B := «lemma:samesidereflexive» A B P h32
  have h34 : NE Q P := «lemma:inequalitysymmetric» P Q h21
  have h35 : BE Q M P := «axiom:betweennesssymmetry» P M Q h23
  have h36 : RA Q P M := «lemma:ray4» Q M P (Or.inl h35) h34
  have h37 : CO A Q B := («lemma:collinearorder» B A Q h29).2.1
  have h38 : SS P M A B := «lemma:sameside2» P P A B Q M h33 h37 h36
  have h39 : SS M P A B := («lemma:samesidesymmetric» P M A B h38).1
  have h54 : NC A B M := by
    have hf : (CO A B M) → False := by
      intro h40
      have h41 : CO A B Q := h30
      have h42 : CO B M Q := «lemma:collinear4» A B M Q h40 h41 h31
      have h43 : CO P M Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23))))
      have h44 : CO M Q P := («lemma:collinearorder» P M Q h43).2.1
      have h45 : CO M Q B := («lemma:collinearorder» B M Q h42).2.1
      have h46 : NE M Q := («lemma:betweennotequal» P M Q h23).1
      have h47 : CO Q P B := «lemma:collinear4» M Q P B h44 h45 h46
      have h48 : CO Q B P := («lemma:collinearorder» Q P B h47).2.2.2.1
      have h49 : CO Q B A := («lemma:collinearorder» A Q B h37).2.1
      have h50 : NE B Q := («lemma:betweennotequal» B C Q h11).2.2
      have h51 : NE Q B := «lemma:inequalitysymmetric» B Q h50
      have h52 : CO B P A := «lemma:collinear4» Q B P A h48 h49 h51
      have h53 : CO A B P := («lemma:collinearorder» B P A h52).2.2.1
      exact nc_co_false h2 h53
    exact nc_of_not_co hf
  obtain ⟨R, h55⟩ := «proposition:12» A B M h31 h54
  obtain ⟨E, h56⟩ := id h55
  have h57 : CO A B R := h56.2.1
  have h58 : RR E R M := h56.2.2.2
  have h59 : RR M R E := «lemma:8.2» E R M h58
  have h60 : CO A B C := («lemma:collinearorder» A C B h25).2.2.2.1
  have h118 : ¬(RR A C M) := by
    intro h61
    have h83 : R = C := by
      have hf : (NE R C) → False := by
        intro h62
        have h63 : CO B A C := («lemma:collinearorder» A B C h60).1
        have h64 : CO A B R := h56.2.1
        have h65 : CO B A R := («lemma:collinearorder» A B R h64).1
        have h66 : NE B A := «lemma:inequalitysymmetric» A B h31
        have h67 : CO A C R := «lemma:collinear4» B A C R h63 h65 h66
        have h68 : RR R C M := «lemma:collinearright» A C M R h61 h67 h62
        have h69 : ¬(RR M R C) := «lemma:8.7» R C M h68
        have h70 : RR M R E := h59
        have h71 : RR E R M := «lemma:8.2» M R E h70
        have h72 : CO A B E := h56.2.2.1
        have h73 : CO A B R := h56.2.1
        have h74 : CO B C R := «lemma:collinear4» A B C R h60 h73 h31
        have h75 : CO B C E := «lemma:collinear4» A B C E h60 h72 h31
        have h76 : NE C B := («lemma:betweennotequal» A C B h1).1
        have h77 : NE B C := «lemma:inequalitysymmetric» C B h76
        have h78 : CO C R E := «lemma:collinear4» B C R E h74 h75 h77
        have h79 : CO E R C := («lemma:collinearorder» C R E h78).2.2.2.2
        have h80 : NE C R := «lemma:inequalitysymmetric» R C h62
        have h81 : RR C R M := «lemma:collinearright» E R M C h71 h79 h80
        have h82 : RR M R C := «lemma:8.2» C R M h81
        exact h69 h82
      exact Classical.byContradiction hf
    have h87 : NE M C := by
      intro h84
      have h85 : CO A B C := h60
      have h86 : CO A B M := by subst h84; exact h60
      exact nc_co_false h54 h86
    have h88 : EE Q C P C := («lemma:congruenceflip» C Q C P h12).1
    have h89 : BE Q M P := «axiom:betweennesssymmetry» P M Q h23
    have h90 : EE Q M P M := («lemma:doublereverse» M P M Q h24).1
    have h91 : RR Q M C := ⟨P, h89, h90, h88, h87⟩
    have h92 : NE C Q := («lemma:betweennotequal» B C Q h11).1
    have h93 : NE Q C := «lemma:inequalitysymmetric» C Q h92
    have h94 : RR E R M := «lemma:8.2» M R E h59
    have h95 : NE Q R := by subst h83; exact h93
    have h96 : CO A B E := h56.2.2.1
    have h97 : CO A B Q := h30
    have h98 : CO A B R := h56.2.1
    have h99 : CO B E R := «lemma:collinear4» A B E R h96 h98 h31
    have h100 : CO B E Q := «lemma:collinear4» A B E Q h96 h97 h31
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
    have h108 : CO A B R := h56.2.1
    have h109 : CO A E R := by subst h107; exact h57
    have h110 : CO A B Q := («lemma:collinearorder» B A Q h29).1
    have h111 : CO A E Q := by subst h107; exact h30
    have h112 : NE A E := by subst h107; exact h31
    have h113 : CO E R Q := «lemma:collinear4» A E R Q h109 h111 h112
    have h114 : RR Q R M := «lemma:collinearright» E R M Q h94 h113 h95
    have h115 : RR Q C M := by subst h83; exact h114
    have h116 : RR M C Q := «lemma:8.2» Q C M h115
    have h117 : ¬(RR Q M C) := «lemma:8.7» M C Q h116
    exact h117 h91
  have h119 : (NC A B M) ∧ (SS M P A B) ∧ (¬(RR A C M)) := ⟨h54, h39, h118⟩
  exact ⟨M, h119⟩

end Euclid
