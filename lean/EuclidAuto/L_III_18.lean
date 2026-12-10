import EuclidAuto.Basic
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearright
import EuclidAuto.L_extension
import EuclidAuto.L_insideoutside
import EuclidAuto.L_legsmallerhypotenuse
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.Prop12
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.18» (J F P Q D E C : 𝕄) (h1 : CI J F P Q) (h2 : TA D E J C) :
    PA F C D E C := by
  obtain ⟨H, R, S, X, h3⟩ := id h2
  have h10 : NE F C := «lemma:centernotoncircle» J F P Q C h1 (by bk)
  have h11 : EE F C P Q := «axiom:circle-center-radius» J F P Q C h1 (by bk)
  have h12 : NE P Q := «axiom:nocollapse» F C P Q h10 h11
  have h15 : CO D C X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D C X by bk)))))
  have h19 : CO D E C := «lemma:collinear4» X D E C (by bk) (by bk) (by bk)
  have h91 : PA F C D E C := by
    have hor : (CO D E F) ∨ (¬(CO D E F)) := Classical.byCases (fun h : CO D E F => Or.inl h) (fun h => Or.inr h)
    rcases hor with h22 | h45
    · have h43 : PA F C D E C := by
        have hf : (¬(PA F C D E C)) → False := by
          intro h23
          have h26 : IC F J := ⟨F, P, Q, h1, Or.inl (show F = F by bk)⟩
          obtain ⟨Y, h27⟩ := «lemma:extension» F C F C h10 h10
          have h29 : OC Y J := «lemma:insideoutside» J F P Q F C Y h1 h12 h26 (by bk) (by bk)
          have h30 : CA F Y J C := ⟨F, P, Q, h1, (show ON C J by bk), (show BE F C Y by bk), h26, h29⟩
          have h32 : CO D F X := «lemma:collinear4» E D F X (by bk) (by bk) (by bk)
          have h35 : CO D F C := «lemma:collinear4» X D F C (by bk) (by bk) (by bk)
          have h37 : CO X F C := «lemma:collinear4» D X F C (by bk) (by bk) (by bk)
          have h39 : CO F C Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F C Y by bk)))))
          have h40 : CO D X Y := «lemma:collinear5» F C D X Y h10 (by bk) (by bk) h39
          have h41 : LC D X J := ⟨F, P, Q, F, Y, C, h1, (show CO D X F by bk), h40, (show CO D X C by bk), h30⟩
          exact (show ¬(LC D X J) by bk) h41
        exact Classical.byContradiction hf
      exact h43
    · have h48 : NC D E F := by
        have hf : (CO D E F) → False := by
          intro h46
          exact (show ¬(CO D E F) by bk) h46
        exact nc_of_not_co hf
      obtain ⟨G, h49⟩ := «proposition:12» D E F (by bk) h48
      obtain ⟨U, h50⟩ := id h49
      have h89 : PA F C D E C := by
        have hor : (G = C) ∨ (NE G C) := Classical.byCases (fun h : G = C => Or.inl h) (fun h => Or.inr h)
        rcases hor with h55 | h59
        · have h57 : PA F C D E C := by subst h55; exact h49
          exact h57
        · have h87 : PA F C D E C := by
            have hf : (¬(PA F C D E C)) → False := by
              intro h60
              have h61 : CO U G C := «lemma:collinear5» D E U G C (by bk) (by bk) (by bk) h19
              have h63 : RR C G F := «lemma:collinearright» U G F C (by bk) h61 (by bk)
              have h64 : LT G F C F := («lemma:legsmallerhypotenuse» C G F h63).2
              have h66 : LT G F P Q := «lemma:lessthancongruence» G F C F P Q h64 (by bk)
              have h67 : EE G F F G := «cn:equalityreverse» G F
              have h68 : LT F G P Q := «lemma:lessthancongruence2» G F P Q F G h66 h67
              have h70 : IC G J := ⟨F, P, Q, h1, Or.inr (h68)⟩
              obtain ⟨Y, h71⟩ := «lemma:extension» G C G C h59 h59
              have h73 : OC Y J := «lemma:insideoutside» J F P Q G C Y h1 h12 h70 (by bk) (by bk)
              have h74 : CA G Y J C := ⟨F, P, Q, h1, (show ON C J by bk), (show BE G C Y by bk), h70, h73⟩
              have h76 : CO D G X := «lemma:collinear4» E D G X (by bk) (by bk) (by bk)
              have h79 : CO D G C := «lemma:collinear4» X D G C (by bk) (by bk) (by bk)
              have h81 : CO X G C := «lemma:collinear4» D X G C (by bk) (by bk) (by bk)
              have h83 : CO G C Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G C Y by bk)))))
              have h84 : CO D X Y := «lemma:collinear5» G C D X Y h59 (by bk) (by bk) h83
              have h85 : LC D X J := ⟨F, P, Q, G, Y, C, h1, (show CO D X G by bk), h84, (show CO D X C by bk), h74⟩
              exact (show ¬(LC D X J) by bk) h85
            exact Classical.byContradiction hf
          exact h87
      exact h89
  exact h91

end Euclid
