import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_planeseparation
import EuclidLean.L_samesidesymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:PGhelper» (E Q S F : 𝕄) (h1 : PR E Q S F) (h2 : OS S E F Q) :
    ∃ Y, (BE E Y F) ∧ (BE S Y Q) := by
  obtain ⟨Y, h3⟩ := id h2
  have h4 : BE S Y Q := h3.1
  have h5 : CO E F Y := h3.2.1
  have h6 : NC E F S := h3.2.2
  have h7 : NC E Q S := («lemma:parallelNC» E Q S F h1).1
  have h8 : NC Q S F := («lemma:parallelNC» E Q S F h1).2.2.1
  have h9 : NC S Q F := («lemma:NCorder» Q S F h8).1
  have h54 : ¬(BE Y E F) := by
    intro h10
    have h11 : BE F E Y := «axiom:betweennesssymmetry» Y E F h10
    obtain ⟨R, h12⟩ := «postulate:Pasch-outer» F E Y S Q h11 h4 h9
    have h13 : BE F R Q := h12.1
    have h14 : BE S E R := h12.2
    have h15 : CO S E R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
    have h16 : BE Q R F := «axiom:betweennesssymmetry» F R Q h13
    have h17 : CO Q F R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h16)))))
    have h18 : E = E := «cn:equalityreflexive» E
    have h19 : CO E Q E := Or.inr (Or.inl h18)
    have h20 : OS S E Q R := ⟨E, h14, h19, h7⟩
    have h21 : NC E Q F := («lemma:parallelNC» E Q S F h1).2.2.2
    have h22 : NE F Q := («lemma:NCdistinct» E Q F h21).2.2.2.2.1
    have h23 : NE E Q := («lemma:NCdistinct» E Q F h21).1
    obtain ⟨W, h24⟩ := «lemma:extension» F Q E Q h22 h23
    have h25 : BE F Q W := h24.1
    have h26 : BE R Q W := «lemma:3.6a» F R Q W h13 h25
    have h37 : NC E Q R := by
      have hf : (CO E Q R) → False := by
        intro h27
        have h28 : CO R F Q := («lemma:collinearorder» Q F R h17).2.2.2.2
        have h29 : NE R Q := («lemma:betweennotequal» F R Q h13).1
        have h30 : NE Q R := «lemma:inequalitysymmetric» R Q h29
        have h31 : CO Q R F := («lemma:collinearorder» R F Q h28).2.2.1
        have h32 : CO Q R E := («lemma:collinearorder» E Q R h27).2.1
        have h33 : Q = Q := «cn:equalityreflexive» Q
        have h34 : CO Q R Q := Or.inr (Or.inl h33)
        have h35 : CO F E Q := «lemma:collinear5» Q R F E Q h30 h31 h32 h34
        have h36 : CO E Q F := («lemma:collinearorder» F E Q h35).2.1
        exact nc_co_false h21 h36
      exact nc_of_not_co hf
    have h38 : Q = Q := «cn:equalityreflexive» Q
    have h39 : CO E Q Q := Or.inr (Or.inr (Or.inl h38))
    have h40 : SS R F E Q := ⟨W, Q, Q, h39, h39, h26, h25, h37, h21⟩
    have h41 : SS F R E Q := («lemma:samesidesymmetric» R F E Q h40).1
    have h42 : OS R E Q S := «lemma:oppositesidesymmetric» S E Q R h20
    have h43 : OS F E Q S := «lemma:planeseparation» F R E Q S h41 h42
    have h44 : OS S E Q F := «lemma:oppositesidesymmetric» F E Q S h43
    obtain ⟨T, h45⟩ := id h44
    have h46 : BE S T F := h45.1
    have h47 : CO E Q T := h45.2.1
    have h48 : NE S F := («lemma:NCdistinct» Q S F h8).2.1
    have h49 : CO S F T := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h46)))))
    have h50 : ME E Q S F := ⟨T, h23, h48, h47, h49⟩
    have h51 : NE T F := («lemma:betweennotequal» S T F h46).1
    have h52 : PR E Q T F := «lemma:collinearparallel» E Q S F T h1 h49 h51
    have h53 : NC E Q T := («lemma:parallelNC» E Q T F h52).1
    exact nc_co_false h53 h47
  have h66 : ¬(BE E F Y) := by
    intro h55
    have h56 : NC S Q E := («lemma:NCorder» E Q S h7).2.2.2.2
    obtain ⟨R, h57⟩ := «postulate:Pasch-outer» E F Y S Q h55 h4 h56
    have h58 : BE E R Q := h57.1
    have h59 : BE S F R := h57.2
    have h60 : CO E Q R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h58)))))
    have h61 : CO S F R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h59))))
    have h62 : NE F R := («lemma:betweennotequal» S F R h59).1
    have h63 : NE R F := «lemma:inequalitysymmetric» F R h62
    have h64 : PR E Q R F := «lemma:collinearparallel» E Q S F R h1 h61 h63
    have h65 : NC E Q R := («lemma:parallelNC» E Q R F h64).1
    exact nc_co_false h65 h60
  have h71 : NE Y E := by
    intro h67
    have h68 : BE S E Q := by subst h67; exact h4
    have h69 : CO S E Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h68))))
    have h70 : NC S E Q := («lemma:NCorder» E Q S h7).2.2.1
    exact nc_co_false h70 h69
  have h76 : NE Y F := by
    intro h72
    have h73 : BE S F Q := by subst h72; exact h4
    have h74 : CO S F Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h73))))
    have h75 : NC S F Q := («lemma:NCorder» Q S F h8).2.1
    exact nc_co_false h75 h74
  have h77 : NC E Q F := («lemma:parallelNC» E Q S F h1).2.2.2
  have h78 : NE E F := («lemma:NCdistinct» E F S h6).1
  have h79 : NE E Y := «lemma:inequalitysymmetric» Y E h71
  have h80 : NE F Y := «lemma:inequalitysymmetric» Y F h76
  have h81 : (E = F) ∨ (E = Y) ∨ (F = Y) ∨ (BE F E Y) ∨ (BE E F Y) ∨ (BE E Y F) := h5
  have h111 : BE E Y F := by
    rcases h81 with h83 | h88 | h93 | h98 | h104 | h109
    · have h86 : BE E Y F := by
        have hf : (¬(BE E Y F)) → False := by
          intro h84
          have h85 : NE E F := h78
          exact h85 h83
        exact Classical.byContradiction hf
      exact h86
    · have h91 : BE E Y F := by
        have hf : (¬(BE E Y F)) → False := by
          intro h89
          have h90 : NE E Y := h79
          exact h90 h88
        exact Classical.byContradiction hf
      exact h91
    · have h96 : BE E Y F := by
        have hf : (¬(BE E Y F)) → False := by
          intro h94
          have h95 : NE F Y := h80
          exact h95 h93
        exact Classical.byContradiction hf
      exact h96
    · have h102 : BE E Y F := by
        have hf : (¬(BE E Y F)) → False := by
          intro h99
          have h100 : BE Y E F := «axiom:betweennesssymmetry» F E Y h98
          have h101 : ¬(BE Y E F) := h54
          exact h101 h100
        exact Classical.byContradiction hf
      exact h102
    · have h107 : BE E Y F := by
        have hf : (¬(BE E Y F)) → False := by
          intro h105
          have h106 : ¬(BE E F Y) := h66
          exact h106 h104
        exact Classical.byContradiction hf
      exact h107
    · exact h109
  have h113 : (BE E Y F) ∧ (BE S Y Q) := ⟨h111, h4⟩
  exact ⟨Y, h113⟩

end Euclid
