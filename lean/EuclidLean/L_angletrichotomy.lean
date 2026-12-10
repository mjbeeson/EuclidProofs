import EuclidLean.Basic
import EuclidLean.L_3_7a
import EuclidLean.L_angleordertransitive
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoffunique
import EuclidLean.L_ray3
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.L_sameside2
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop07

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angletrichotomy» (A B C D E F : 𝕄) (h1 : AO A B C D E F) :
    ¬(AO D E F A B C) := by
  have h132 : ¬(AO D E F A B C) := by
    intro h2
    have h3 : AO A B C A B C := «lemma:angleordertransitive» A B C D E F A B C h1 h2
    obtain ⟨G, H, J, h4⟩ := id h3
    have h5 : BE G H J := h4.1
    have h6 : RA B A G := h4.2.1
    have h7 : RA B C J := h4.2.2.1
    have h8 : EA A B C A B H := h4.2.2.2
    obtain ⟨U, V, u, v, h9⟩ := id h8
    have h10 : RA B A U := h9.1
    have h11 : RA B C V := h9.2.1
    have h12 : RA B A u := h9.2.2.1
    have h13 : RA B H v := h9.2.2.2.1
    have h14 : EE B U B u := h9.2.2.2.2.1
    have h15 : EE B V B v := h9.2.2.2.2.2.1
    have h16 : EE U V u v := h9.2.2.2.2.2.2.1
    have h17 : NC A B C := h9.2.2.2.2.2.2.2
    have h20 : NE A B := by
      intro h18
      have h19 : CO A B C := Or.inl h18
      exact nc_co_false h17 h19
    have h21 : U = u := «lemma:layoffunique» B A U u h10 h12 h14
    have h22 : EE U V U v := by subst h21; exact h16
    have h23 : CO B A G := «lemma:rayimpliescollinear» B A G h6
    have h24 : NE G H := («lemma:betweennotequal» G H J h5).2.1
    have h25 : NE H G := «lemma:inequalitysymmetric» G H h24
    obtain ⟨P, h26⟩ := «lemma:extension» H G H G h25 h25
    have h35 : NC B A J := by
      have hf : (CO B A J) → False := by
        intro h27
        have h28 : CO B C J := «lemma:rayimpliescollinear» B C J h7
        have h29 : CO J B A := («lemma:collinearorder» B A J h27).2.2.1
        have h30 : CO J B C := («lemma:collinearorder» B C J h28).2.2.1
        have h31 : NE B J := «lemma:raystrict» B C J h7
        have h32 : NE J B := «lemma:inequalitysymmetric» B J h31
        have h33 : CO B A C := «lemma:collinear4» J B A C h29 h30 h32
        have h34 : CO A B C := («lemma:collinearorder» B A C h33).1
        exact nc_co_false h17 h34
      exact nc_of_not_co hf
    have h67 : NC B U H := by
      have hf : (CO B U H) → False := by
        intro h36
        have h37 : CO B A U := «lemma:rayimpliescollinear» B A U h10
        have h38 : CO U B A := («lemma:collinearorder» B A U h37).2.2.1
        have h39 : CO U B H := («lemma:collinearorder» B U H h36).1
        have h40 : NE B U := «lemma:raystrict» B A U h10
        have h41 : NE U B := «lemma:inequalitysymmetric» B U h40
        have h42 : CO B A H := «lemma:collinear4» U B A H h38 h39 h41
        have h43 : CO B A G := h23
        have h44 : CO A B G := («lemma:collinearorder» B A G h43).1
        have h45 : CO A B H := («lemma:collinearorder» B A H h42).1
        have h46 : CO B G H := «lemma:collinear4» A B G H h44 h45 h20
        have h47 : CO G H B := («lemma:collinearorder» B G H h46).2.1
        have h48 : CO G H J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
        have h49 : NE G H := («lemma:betweennotequal» G H J h5).2.1
        have h50 : CO H B J := «lemma:collinear4» G H B J h47 h48 h49
        have h51 : CO H B A := («lemma:collinearorder» B A H h42).2.2.1
        have h55 : H = B := by
          have hf : (NE H B) → False := by
            intro h52
            have h53 : CO B J A := «lemma:collinear4» H B J A h50 h51 h52
            have h54 : CO B A J := («lemma:collinearorder» B J A h53).2.2.2.1
            exact nc_co_false h35 h54
          exact Classical.byContradiction hf
        have h56 : BE G B J := by subst h55; exact h5
        have h57 : CO G B J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h56))))
        have h58 : CO B G J := («lemma:collinearorder» G B J h57).1
        have h59 : CO B G A := («lemma:collinearorder» A B G h44).2.1
        have h60 : NE B G := «lemma:raystrict» B A G h6
        have h61 : CO G J A := «lemma:collinear4» B G J A h58 h59 h60
        have h62 : CO G J B := («lemma:collinearorder» B G J h58).2.1
        have h63 : NE G J := («lemma:betweennotequal» G B J h56).2.2
        have h64 : CO J A B := «lemma:collinear4» G J A B h61 h62 h63
        have h65 : CO B A J := («lemma:collinearorder» J A B h64).2.2.2.2
        have h66 : NC B A J := h35
        exact nc_co_false h66 h65
      exact nc_of_not_co hf
    have h68 : RA B A U := h9.1
    have h69 : RA B A G := h4.2.1
    have h70 : RA B G U := «lemma:ray3» B A G U h69 h68
    have h71 : CO B G U := «lemma:rayimpliescollinear» B G U h70
    have h72 : CO B U G := («lemma:collinearorder» B G U h71).2.2.2.1
    have h73 : BE H G P := h26.1
    have h74 : BE J H G := «axiom:betweennesssymmetry» G H J h5
    have h75 : BE J G P := «lemma:3.7a» J H G P h74 h73
    have h76 : NC B U H := h67
    have h92 : NC B U J := by
      have hf : (CO B U J) → False := by
        intro h77
        have h78 : CO B C J := «lemma:rayimpliescollinear» B C J h7
        have h79 : CO B J C := («lemma:collinearorder» B C J h78).2.2.2.1
        have h80 : CO B A U := «lemma:rayimpliescollinear» B A U h68
        have h81 : CO U B A := («lemma:collinearorder» B A U h80).2.2.1
        have h82 : CO U B J := («lemma:collinearorder» B U J h77).1
        have h83 : NE B U := «lemma:raystrict» B G U h70
        have h84 : NE U B := «lemma:inequalitysymmetric» B U h83
        have h85 : CO B A J := «lemma:collinear4» U B A J h81 h82 h84
        have h86 : CO J B C := («lemma:collinearorder» B J C h79).1
        have h87 : CO J B A := («lemma:collinearorder» B A J h85).2.2.1
        have h88 : NE B J := «lemma:raystrict» B C J h7
        have h89 : NE J B := «lemma:inequalitysymmetric» B J h88
        have h90 : CO B C A := «lemma:collinear4» J B C A h86 h87 h89
        have h91 : CO A B C := («lemma:collinearorder» B C A h90).2.2.1
        exact nc_co_false h17 h91
      exact nc_of_not_co hf
    have h93 : SS J H B U := ⟨P, G, G, h72, h72, h75, h73, h92, h76⟩
    have h94 : SS H J B U := («lemma:samesidesymmetric» J H B U h93).1
    have h95 : RA B J V := «lemma:ray3» B C J V h7 h11
    have h96 : B = B := «cn:equalityreflexive» B
    have h97 : CO B B U := Or.inl h96
    have h98 : SS H V B U := «lemma:sameside2» H J B U B V h94 h97 h95
    have h99 : SS V H B U := («lemma:samesidesymmetric» H V B U h98).1
    have h100 : SS V v B U := «lemma:sameside2» V H B U B v h99 h97 h13
    have h101 : NE B U := «lemma:raystrict» B G U h70
    have h102 : EE V B v B := («lemma:congruenceflip» B V B v h15).1
    have h103 : EE V U v U := («lemma:congruenceflip» U V U v h22).1
    have h104 : V = v := «proposition:07» B U V v h101 h102 h103 h100
    have h105 : RA B H V := by subst h104; exact h13
    have h106 : CO B H V := «lemma:rayimpliescollinear» B H V h105
    have h107 : CO B J V := «lemma:rayimpliescollinear» B J V h95
    have h108 : CO V B J := («lemma:collinearorder» B J V h107).2.2.1
    have h109 : CO V B H := («lemma:collinearorder» B H V h106).2.2.1
    have h110 : NE B V := «lemma:raystrict» B H V h105
    have h111 : NE V B := «lemma:inequalitysymmetric» B V h110
    have h112 : CO B J H := «lemma:collinear4» V B J H h108 h109 h111
    have h113 : CO G H J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    have h114 : CO H J B := («lemma:collinearorder» B J H h112).2.2.2.2
    have h115 : CO H J G := («lemma:collinearorder» G H J h113).2.1
    have h116 : NE J H := («lemma:betweennotequal» J H G h74).2.1
    have h117 : NE H J := «lemma:inequalitysymmetric» J H h116
    have h118 : CO J B G := «lemma:collinear4» H J B G h114 h115 h117
    have h119 : CO B C J := «lemma:rayimpliescollinear» B C J h7
    have h120 : CO J B C := («lemma:collinearorder» B C J h119).2.2.1
    have h121 : NE B J := «lemma:raystrict» B C J h7
    have h122 : NE J B := «lemma:inequalitysymmetric» B J h121
    have h123 : CO B G C := «lemma:collinear4» J B G C h118 h120 h122
    have h124 : CO G B C := («lemma:collinearorder» B G C h123).1
    have h125 : CO B A G := «lemma:rayimpliescollinear» B A G h69
    have h126 : CO G B A := («lemma:collinearorder» B A G h125).2.2.1
    have h127 : NE B G := «lemma:raystrict» B A G h69
    have h128 : NE G B := «lemma:inequalitysymmetric» B G h127
    have h129 : CO B C A := «lemma:collinear4» G B C A h124 h126 h128
    have h130 : CO A B C := («lemma:collinearorder» B C A h129).2.2.1
    have h131 : NC A B C := h9.2.2.2.2.2.2.2
    exact nc_co_false h131 h130
  exact h132

end Euclid
