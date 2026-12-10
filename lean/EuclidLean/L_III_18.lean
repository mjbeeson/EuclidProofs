import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_insideoutside
import EuclidLean.L_legsmallerhypotenuse
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.Prop12

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.18» (J F P Q D E C : 𝕄) (h1 : CI J F P Q) (h2 : TA D E J C) :
    PA F C D E C := by
  obtain ⟨H, R, S, X, h3⟩ := id h2
  have h4 : ON C J := h3.2.1
  have h5 : BE D C X := h3.2.2.1
  have h6 : ¬(LC D X J) := h3.2.2.2.1
  have h7 : CO D E X := h3.2.2.2.2.1
  have h8 : NE D E := h3.2.2.2.2.2
  have h9 : NE E D := «lemma:inequalitysymmetric» D E h8
  have h10 : NE F C := «lemma:centernotoncircle» J F P Q C h1 h4
  have h11 : EE F C P Q := «axiom:circle-center-radius» J F P Q C h1 h4
  have h12 : NE P Q := «axiom:nocollapse» F C P Q h10 h11
  have h13 : NE D X := («lemma:betweennotequal» D C X h5).2.2
  have h14 : NE X D := «lemma:inequalitysymmetric» D X h13
  have h15 : CO D C X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h16 : CO D X C := («lemma:collinearorder» D C X h15).2.2.2.1
  have h17 : CO X D C := («lemma:collinearorder» D X C h16).1
  have h18 : CO X D E := («lemma:collinearorder» D E X h7).2.2.1
  have h19 : CO D E C := «lemma:collinear4» X D E C h18 h17 h14
  have h20 : CO E D X := («lemma:collinearorder» D E X h7).1
  have h91 : PA F C D E C := by
    have hor : (CO D E F) ∨ (¬(CO D E F)) := Classical.byCases (fun h : CO D E F => Or.inl h) (fun h => Or.inr h)
    rcases hor with h22 | h45
    · have h43 : PA F C D E C := by
        have hf : (¬(PA F C D E C)) → False := by
          intro h23
          have h24 : F = F := «cn:equalityreflexive» F
          have h25 : (F = F) ∨ (LT F F P Q) := Or.inl h24
          have h26 : IC F J := ⟨F, P, Q, h1, Or.inl h24⟩
          obtain ⟨Y, h27⟩ := «lemma:extension» F C F C h10 h10
          have h28 : BE F C Y := h27.1
          have h29 : OC Y J := «lemma:insideoutside» J F P Q F C Y h1 h12 h26 h4 h28
          have h30 : CA F Y J C := ⟨F, P, Q, h1, h4, h28, h26, h29⟩
          have h31 : CO E D F := («lemma:collinearorder» D E F h22).1
          have h32 : CO D F X := «lemma:collinear4» E D F X h31 h20 h9
          have h33 : CO D X F := («lemma:collinearorder» D F X h32).2.2.2.1
          have h34 : CO X D F := («lemma:collinearorder» D X F h33).1
          have h35 : CO D F C := «lemma:collinear4» X D F C h34 h17 h14
          have h36 : CO F C D := («lemma:collinearorder» D F C h35).2.1
          have h37 : CO X F C := «lemma:collinear4» D X F C h33 h16 h13
          have h38 : CO F C X := («lemma:collinearorder» X F C h37).2.1
          have h39 : CO F C Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h28))))
          have h40 : CO D X Y := «lemma:collinear5» F C D X Y h10 h36 h38 h39
          have h41 : LC D X J := ⟨F, P, Q, F, Y, C, h1, h33, h40, h16, h30⟩
          have h42 : ¬(LC D X J) := h3.2.2.2.1
          exact h42 h41
        exact Classical.byContradiction hf
      exact h43
    · have h48 : NC D E F := by
        have hf : (CO D E F) → False := by
          intro h46
          have h47 : ¬(CO D E F) := h45
          exact h47 h46
        exact nc_of_not_co hf
      obtain ⟨G, h49⟩ := «proposition:12» D E F h8 h48
      obtain ⟨U, h50⟩ := id h49
      have h51 : CO D E G := h50.2.1
      have h52 : CO D E U := h50.2.2.1
      have h53 : RR U G F := h50.2.2.2
      have h89 : PA F C D E C := by
        have hor : (G = C) ∨ (NE G C) := Classical.byCases (fun h : G = C => Or.inl h) (fun h => Or.inr h)
        rcases hor with h55 | h59
        · have h56 : C = G := «lemma:equalitysymmetric» G C h55
          have h57 : PA F C D E C := by subst h55; exact h49
          exact h57
        · have h87 : PA F C D E C := by
            have hf : (¬(PA F C D E C)) → False := by
              intro h60
              have h61 : CO U G C := «lemma:collinear5» D E U G C h8 h52 h51 h19
              have h62 : NE C G := «lemma:inequalitysymmetric» G C h59
              have h63 : RR C G F := «lemma:collinearright» U G F C h53 h61 h62
              have h64 : LT G F C F := («lemma:legsmallerhypotenuse» C G F h63).2
              have h65 : EE C F P Q := («lemma:congruenceflip» F C P Q h11).2.1
              have h66 : LT G F P Q := «lemma:lessthancongruence» G F C F P Q h64 h65
              have h67 : EE G F F G := «cn:equalityreverse» G F
              have h68 : LT F G P Q := «lemma:lessthancongruence2» G F P Q F G h66 h67
              have h69 : (G = F) ∨ (LT F G P Q) := Or.inr (h68)
              have h70 : IC G J := ⟨F, P, Q, h1, Or.inr (h68)⟩
              obtain ⟨Y, h71⟩ := «lemma:extension» G C G C h59 h59
              have h72 : BE G C Y := h71.1
              have h73 : OC Y J := «lemma:insideoutside» J F P Q G C Y h1 h12 h70 h4 h72
              have h74 : CA G Y J C := ⟨F, P, Q, h1, h4, h72, h70, h73⟩
              have h75 : CO E D G := («lemma:collinearorder» D E G h51).1
              have h76 : CO D G X := «lemma:collinear4» E D G X h75 h20 h9
              have h77 : CO D X G := («lemma:collinearorder» D G X h76).2.2.2.1
              have h78 : CO X D G := («lemma:collinearorder» D X G h77).1
              have h79 : CO D G C := «lemma:collinear4» X D G C h78 h17 h14
              have h80 : CO G C D := («lemma:collinearorder» D G C h79).2.1
              have h81 : CO X G C := «lemma:collinear4» D X G C h77 h16 h13
              have h82 : CO G C X := («lemma:collinearorder» X G C h81).2.1
              have h83 : CO G C Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h72))))
              have h84 : CO D X Y := «lemma:collinear5» G C D X Y h59 h80 h82 h83
              have h85 : LC D X J := ⟨F, P, Q, G, Y, C, h1, h77, h84, h16, h74⟩
              have h86 : ¬(LC D X J) := h3.2.2.2.1
              exact h86 h85
            exact Classical.byContradiction hf
          exact h87
      exact h89
  exact h91

end Euclid
