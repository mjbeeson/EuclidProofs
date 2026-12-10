import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_7a
import EuclidLean.L_9_5a
import EuclidLean.L_9_5b
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray1
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:sameside2» (E F A C B G : 𝕄) (h1 : SS E F A C) (h2 : CO A B C) (h3 : RA B F G) :
    SS E G A C := by
  obtain ⟨Q, U, V, h4⟩ := id h1
  have h5 : CO A C U := h4.1
  have h6 : CO A C V := h4.2.1
  have h7 : BE E U Q := h4.2.2.1
  have h8 : BE F V Q := h4.2.2.2.1
  have h9 : NC A C E := h4.2.2.2.2.1
  have h10 : NC A C F := h4.2.2.2.2.2
  have h11 : OS F A C Q := ⟨V, h8, h6, h10⟩
  have h12 : CO A C B := («lemma:collinearorder» A B C h2).2.2.2.1
  have h16 : NE A C := by
    intro h13
    have h14 : CO A C F := Or.inl h13
    have h15 : NC A C F := h4.2.2.2.2.2
    exact nc_co_false h15 h14
  have h17 : CO B F G := «lemma:rayimpliescollinear» B F G h3
  have h18 : CO B G F := («lemma:collinearorder» B F G h17).2.2.2.1
  have h19 : CO A C B := («lemma:collinearorder» A B C h2).2.2.2.1
  have h119 : OS G A C Q := by
    have hf : (¬(OS G A C Q)) → False := by
      intro h20
      have h23 : NE F G := by
        intro h21
        have h22 : OS G A C Q := by subst h21; exact h11
        exact h20 h22
      have h64 : NE B V := by
        intro h24
        have h25 : BE F B Q := by subst h24; exact h8
        have h26 : (BE B G F) ∨ (F = G) ∨ (BE B F G) := «lemma:ray1» B F G h3
        have h41 : BE G B Q := by
          rcases h26 with h28 | h32 | h37
          · have h29 : BE F G B := «axiom:betweennesssymmetry» B G F h28
            have h30 : BE G B Q := «lemma:3.6a» F G B Q h29 h25
            exact h30
          · have h35 : BE G B Q := by
              have hf : (¬(BE G B Q)) → False := by
                intro h33
                have h34 : NE F G := h23
                exact h34 h32
              exact Classical.byContradiction hf
            exact h35
          · have h38 : BE G F B := «axiom:betweennesssymmetry» B F G h37
            have h39 : BE G B Q := «lemma:3.7a» G F B Q h38 h25
            exact h39
        have h62 : NC A C G := by
          have hf : (CO A C G) → False := by
            intro h42
            have h43 : CO A C B := («lemma:collinearorder» A B C h2).2.2.2.1
            have h44 : CO C G B := «lemma:collinear4» A C G B h42 h43 h16
            have h45 : CO G B C := («lemma:collinearorder» C G B h44).2.1
            have h46 : CO G B F := («lemma:collinearorder» B G F h18).1
            have h47 : NE B G := «lemma:raystrict» B F G h3
            have h48 : NE G B := «lemma:inequalitysymmetric» B G h47
            have h49 : CO B C F := «lemma:collinear4» G B C F h45 h46 h48
            have h54 : B = C := by
              have hf : (NE B C) → False := by
                intro h50
                have h51 : CO B C A := («lemma:collinearorder» A B C h2).2.1
                have h52 : CO C F A := «lemma:collinear4» B C F A h49 h51 h50
                have h53 : CO A C F := («lemma:collinearorder» C F A h52).2.2.1
                exact nc_co_false h10 h53
              exact Classical.byContradiction hf
            have h55 : CO A B G := by subst h54; exact h42
            have h56 : CO G B A := («lemma:collinearorder» A B G h55).2.2.2.2
            have h57 : CO G B F := h46
            have h58 : CO B A F := «lemma:collinear4» G B A F h56 h57 h48
            have h59 : CO A B F := («lemma:collinearorder» B A F h58).1
            have h60 : CO A C F := by subst h54; exact h59
            have h61 : NC A C F := h4.2.2.2.2.2
            exact nc_co_false h61 h60
          exact nc_of_not_co hf
        have h63 : OS G A C Q := ⟨B, h41, h19, h62⟩
        exact h20 h63
      have h97 : NC Q F B := by
        have hf : (CO Q F B) → False := by
          intro h65
          have h66 : CO F V Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
          have h67 : CO Q F V := («lemma:collinearorder» F V Q h66).2.2.1
          have h68 : NE F Q := («lemma:betweennotequal» F V Q h8).2.2
          have h69 : NE Q F := «lemma:inequalitysymmetric» F Q h68
          have h70 : CO F B V := «lemma:collinear4» Q F B V h65 h67 h69
          have h71 : NE A C := h16
          have h72 : CO C B V := «lemma:collinear4» A C B V h19 h6 h71
          have h73 : CO B V F := («lemma:collinearorder» F B V h70).2.1
          have h74 : CO B V C := («lemma:collinearorder» C B V h72).2.1
          have h75 : CO V F C := «lemma:collinear4» B V F C h73 h74 h64
          have h76 : CO V C F := («lemma:collinearorder» V F C h75).2.2.2.1
          have h77 : CO V C A := («lemma:collinearorder» A C V h6).2.2.2.2
          have h82 : V = C := by
            have hf : (NE V C) → False := by
              intro h78
              have h79 : CO C F A := «lemma:collinear4» V C F A h76 h77 h78
              have h80 : CO A C F := («lemma:collinearorder» C F A h79).2.2.1
              have h81 : NC A C F := h4.2.2.2.2.2
              exact nc_co_false h81 h80
            exact Classical.byContradiction hf
          have h83 : NE A C := h16
          have h84 : NE A V := by subst h82; exact h16
          have h85 : NE V A := «lemma:inequalitysymmetric» A V h84
          have h86 : CO C A B := («lemma:collinearorder» A C B h19).1
          have h87 : CO C A V := («lemma:collinearorder» A C V h6).1
          have h88 : NE C A := «lemma:inequalitysymmetric» A C h83
          have h89 : CO A B V := «lemma:collinear4» C A B V h86 h87 h88
          have h90 : CO B V A := («lemma:collinearorder» A B V h89).2.1
          have h91 : CO V F A := «lemma:collinear4» B V F A h73 h90 h64
          have h92 : CO V A F := («lemma:collinearorder» V F A h91).2.2.2.1
          have h93 : CO V A C := («lemma:collinearorder» A C V h6).2.2.1
          have h94 : CO A F C := «lemma:collinear4» V A F C h92 h93 h85
          have h95 : CO A C F := («lemma:collinearorder» A F C h94).2.2.2.1
          have h96 : NC A C F := h4.2.2.2.2.2
          exact nc_co_false h96 h95
        exact nc_of_not_co hf
      have h98 : (BE B G F) ∨ (F = G) ∨ (BE B F G) := «lemma:ray1» B F G h3
      have h118 : OS G A C Q := by
        rcases h98 with h100 | h103 | h106
        · have h101 : OS G A C Q := «lemma:9.5b» F A C Q B G h11 h100 h97 h19
          exact h101
        · have h104 : OS G A C Q := by subst h103; exact h11
          exact h104
        · have h115 : NC B G Q := by
            have hf : (CO B G Q) → False := by
              intro h107
              have h108 : CO G B F := («lemma:collinearorder» B G F h18).1
              have h109 : NE B G := («lemma:betweennotequal» B F G h106).2.2
              have h110 : NE G B := «lemma:inequalitysymmetric» B G h109
              have h111 : CO G B Q := («lemma:collinearorder» B G Q h107).1
              have h112 : CO B F Q := «lemma:collinear4» G B F Q h108 h111 h110
              have h113 : CO Q F B := («lemma:collinearorder» B F Q h112).2.2.2.2
              have h114 : NC Q F B := h97
              exact nc_co_false h114 h113
            exact nc_of_not_co hf
          have h116 : OS G A C Q := «lemma:9.5a» F A C Q B G h11 h106 h115 h19
          exact h116
      exact h20 h118
    exact Classical.byContradiction hf
  obtain ⟨H, h120⟩ := id h119
  have h121 : NC A C G := h120.2.2
  have h122 : BE G H Q := h120.1
  have h123 : CO A C H := h120.2.1
  have h124 : SS E G A C := ⟨Q, U, H, h5, h123, h7, h122, h9, h121⟩
  exact h124

end Euclid
