import EuclidAuto.Basic
import EuclidAuto.L_III_18
import EuclidAuto.L_NChelper
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_extension
import EuclidAuto.L_insidenoton
import EuclidAuto.L_insideoutside
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_twosides
import EuclidAuto.Prop10
import EuclidAuto.PropIII_02
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.32A» (J G P Q E F B D : 𝕄) (h1 : CI J G P Q) (h2 : TA E F J B) (h3 : ON D J) (h4 : NE D B) :
    SS D G E F := by
  obtain ⟨c, p, q, x, h5⟩ := id h2
  have h11 : NE G B := «lemma:centernotoncircle» J G P Q B h1 (by bk)
  have h12 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 (by bk)
  have h13 : NE P Q := «axiom:nocollapse» G B P Q h11 h12
  have h14 : EE G D P Q := «axiom:circle-center-radius» J G P Q D h1 h3
  have h15 : NE G D := «lemma:centernotoncircle» J G P Q D h1 h3
  have h19 : CO E F E := Or.inr (Or.inl (show E = E by bk))
  have h21 : CO E B x := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E B x by bk)))))
  have h25 : CO E x E := Or.inr (Or.inl (show E = E by bk))
  have h26 : CO E F B := «lemma:collinear5» E x E F B (by bk) h25 (by bk) (by bk)
  have h27 : PA G B E F B := «lemma:III.18» J G P Q E F B h1 h2
  obtain ⟨y, h28⟩ := id h27
  have h31 : NC y B G := «lemma:rightangleNC» y B G (by bk)
  have h33 : CO y B E := «lemma:collinear5» E F y B E (by bk) (by bk) h26 h19
  have h35 : CO E F F := Or.inr (Or.inr (Or.inl (show F = F by bk)))
  have h36 : CO y B F := «lemma:collinear5» E F y B F (by bk) (by bk) h26 h35
  have h37 : NC E F G := «lemma:NChelper» y B G E F h31 h33 h36 (by bk)
  have h106 : SS D G E F := by
    have hor : (CO E F D) ∨ (¬(CO E F D)) := Classical.byCases (fun h : CO E F D => Or.inl h) (fun h => Or.inr h)
    rcases hor with h39 | h66
    · have h64 : SS D G E F := by
        have hf : (¬(SS D G E F)) → False := by
          intro h40
          obtain ⟨M, h41⟩ := «proposition:10» B D (by bk)
          have h43 : IC M J := «proposition:III.02» J G P Q B D M h1 (by bk) h3 (by bk)
          obtain ⟨Y, h45⟩ := «lemma:extension» M D M D (by bk) (by bk)
          have h47 : OC Y J := «lemma:insideoutside» J G P Q M D Y h1 h13 h43 h3 (by bk)
          have h48 : CA M Y J D := ⟨G, P, Q, h1, h3, (show BE M D Y by bk), h43, h47⟩
          have h49 : CO B D E := «lemma:collinear5» E F B D E (by bk) h26 h39 h19
          have h50 : CO B D x := «lemma:collinear5» E F B D x (by bk) h26 h39 (by bk)
          have h51 : CO B M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B M D by bk)))))
          have h53 : CO E x M := «lemma:collinear5» B D E x M (by bk) h49 h50 (by bk)
          have h54 : CO M D Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE M D Y by bk)))))
          have h56 : CO D B Y := «lemma:collinear4» M D B Y (by bk) h54 (by bk)
          have h58 : CO E x Y := «lemma:collinear5» B D E x Y (by bk) h49 h50 (by bk)
          have h60 : CO B D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
          have h61 : CO E x D := «lemma:collinear5» B D E x D (by bk) h49 h50 h60
          have h62 : LC E x J := ⟨G, P, Q, M, Y, D, h1, h53, h58, h61, h48⟩
          exact (show ¬(LC E x J) by bk) h62
        exact Classical.byContradiction hf
      exact h64
    · have h69 : NC E F D := by
        have hf : (CO E F D) → False := by
          intro h67
          exact (show ¬(CO E F D) by bk) h67
        exact nc_of_not_co hf
      have h70 : (SS D G E F) ∨ (OS D E F G) := «lemma:twosides» E F D G (by bk) (by bk) h69 h37
      have h104 : SS D G E F := by
        rcases h70 with h72 | h74
        · exact h72
        · have h102 : SS D G E F := by
            have hf : (¬(SS D G E F)) → False := by
              intro h75
              obtain ⟨z, h76⟩ := id h74
              have h81 : LT G z G D := ⟨z, (show BE G z D by bk), (show EE G z G z by bk)⟩
              have h82 : LT G z P Q := «lemma:lessthancongruence» G z G D P Q h81 h14
              have h84 : IC z J := ⟨G, P, Q, h1, Or.inr (h82)⟩
              have h85 : ¬(ON z J) := «lemma:insidenoton» J G P Q z h1 h84 h13
              have h90 : NE z B := by
                intro h86
                have h88 : ON z J := by have hr := (show ON B J by bk); subst h86; exact hr
                exact (show ¬(ON z J) by bk) h88
              obtain ⟨Y, h91⟩ := «lemma:extension» z B z B h90 h90
              have h93 : OC Y J := «lemma:insideoutside» J G P Q z B Y h1 h13 h84 (by bk) (by bk)
              have h94 : CA z Y J B := ⟨G, P, Q, h1, (show ON B J by bk), (show BE z B Y by bk), h84, h93⟩
              have h95 : CO E x z := «lemma:collinear5» E F E x z (by bk) h19 (by bk) (by bk)
              have h96 : CO z B E := «lemma:collinear5» E x z B E (by bk) h95 (by bk) h25
              have h97 : CO z B x := «lemma:collinear5» E F z B x (by bk) (by bk) h26 (by bk)
              have h98 : CO z B Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE z B Y by bk)))))
              have h99 : CO E x Y := «lemma:collinear5» z B E x Y h90 h96 h97 h98
              have h100 : LC E x J := ⟨G, P, Q, z, Y, B, h1, h95, h99, (show CO E x B by bk), h94⟩
              exact (show ¬(LC E x J) by bk) h100
            exact Classical.byContradiction hf
          exact h102
      exact h104
  exact h106

end Euclid
