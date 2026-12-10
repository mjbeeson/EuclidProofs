import EuclidLean.Basic
import EuclidLean.L_III_18
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_insidenoton
import EuclidLean.L_insideoutside
import EuclidLean.L_lessthancongruence
import EuclidLean.L_rightangleNC
import EuclidLean.L_twosides
import EuclidLean.Prop10
import EuclidLean.PropIII_02

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.32A» (J G P Q E F B D : 𝕄) (h1 : CI J G P Q) (h2 : TA E F J B) (h3 : ON D J) (h4 : NE D B) :
    SS D G E F := by
  obtain ⟨c, p, q, x, h5⟩ := id h2
  have h6 : ON B J := h5.2.1
  have h7 : BE E B x := h5.2.2.1
  have h8 : ¬(LC E x J) := h5.2.2.2.1
  have h9 : CO E F x := h5.2.2.2.2.1
  have h10 : NE E F := h5.2.2.2.2.2
  have h11 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h6
  have h12 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h6
  have h13 : NE P Q := «axiom:nocollapse» G B P Q h11 h12
  have h14 : EE G D P Q := «axiom:circle-center-radius» J G P Q D h1 h3
  have h15 : NE G D := «lemma:centernotoncircle» J G P Q D h1 h3
  have h16 : NE D G := «lemma:inequalitysymmetric» G D h15
  have h17 : NE B D := «lemma:inequalitysymmetric» D B h4
  have h18 : E = E := «cn:equalityreflexive» E
  have h19 : CO E F E := Or.inr (Or.inl h18)
  have h20 : NE E B := («lemma:betweennotequal» E B x h7).2.1
  have h21 : CO E B x := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
  have h22 : NE E x := («lemma:betweennotequal» E B x h7).2.2
  have h23 : CO E x B := («lemma:collinearorder» E B x h21).2.2.2.1
  have h24 : CO E x F := («lemma:collinearorder» E F x h9).2.2.2.1
  have h25 : CO E x E := Or.inr (Or.inl h18)
  have h26 : CO E F B := «lemma:collinear5» E x E F B h22 h25 h24 h23
  have h27 : PA G B E F B := «lemma:III.18» J G P Q E F B h1 h2
  obtain ⟨y, h28⟩ := id h27
  have h29 : CO E F y := h28.2.2.1
  have h30 : RR y B G := h28.2.2.2
  have h31 : NC y B G := «lemma:rightangleNC» y B G h30
  have h32 : NE y B := («lemma:NCdistinct» y B G h31).1
  have h33 : CO y B E := «lemma:collinear5» E F y B E h10 h29 h26 h19
  have h34 : F = F := «cn:equalityreflexive» F
  have h35 : CO E F F := Or.inr (Or.inr (Or.inl h34))
  have h36 : CO y B F := «lemma:collinear5» E F y B F h10 h29 h26 h35
  have h37 : NC E F G := «lemma:NChelper» y B G E F h31 h33 h36 h10
  have h106 : SS D G E F := by
    have hor : (CO E F D) ∨ (¬(CO E F D)) := Classical.byCases (fun h : CO E F D => Or.inl h) (fun h => Or.inr h)
    rcases hor with h39 | h66
    · have h64 : SS D G E F := by
        have hf : (¬(SS D G E F)) → False := by
          intro h40
          obtain ⟨M, h41⟩ := «proposition:10» B D h17
          have h42 : BE B M D := h41.1
          have h43 : IC M J := «proposition:III.02» J G P Q B D M h1 h6 h3 h42
          have h44 : NE M D := («lemma:betweennotequal» B M D h42).1
          obtain ⟨Y, h45⟩ := «lemma:extension» M D M D h44 h44
          have h46 : BE M D Y := h45.1
          have h47 : OC Y J := «lemma:insideoutside» J G P Q M D Y h1 h13 h43 h3 h46
          have h48 : CA M Y J D := ⟨G, P, Q, h1, h3, h46, h43, h47⟩
          have h49 : CO B D E := «lemma:collinear5» E F B D E h10 h26 h39 h19
          have h50 : CO B D x := «lemma:collinear5» E F B D x h10 h26 h39 h9
          have h51 : CO B M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h42))))
          have h52 : CO B D M := («lemma:collinearorder» B M D h51).2.2.2.1
          have h53 : CO E x M := «lemma:collinear5» B D E x M h17 h49 h50 h52
          have h54 : CO M D Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h46))))
          have h55 : CO M D B := («lemma:collinearorder» B M D h51).2.1
          have h56 : CO D B Y := «lemma:collinear4» M D B Y h55 h54 h44
          have h57 : CO B D Y := («lemma:collinearorder» D B Y h56).1
          have h58 : CO E x Y := «lemma:collinear5» B D E x Y h17 h49 h50 h57
          have h59 : D = D := «cn:equalityreflexive» D
          have h60 : CO B D D := Or.inr (Or.inr (Or.inl h59))
          have h61 : CO E x D := «lemma:collinear5» B D E x D h17 h49 h50 h60
          have h62 : LC E x J := ⟨G, P, Q, M, Y, D, h1, h53, h58, h61, h48⟩
          have h63 : ¬(LC E x J) := h5.2.2.2.1
          exact h63 h62
        exact Classical.byContradiction hf
      exact h64
    · have h69 : NC E F D := by
        have hf : (CO E F D) → False := by
          intro h67
          have h68 : ¬(CO E F D) := h66
          exact h68 h67
        exact nc_of_not_co hf
      have h70 : (SS D G E F) ∨ (OS D E F G) := «lemma:twosides» E F D G h10 h16 h69 h37
      have h104 : SS D G E F := by
        rcases h70 with h72 | h74
        · exact h72
        · have h102 : SS D G E F := by
            have hf : (¬(SS D G E F)) → False := by
              intro h75
              obtain ⟨z, h76⟩ := id h74
              have h77 : BE D z G := h76.1
              have h78 : CO E F z := h76.2.1
              have h79 : BE G z D := «axiom:betweennesssymmetry» D z G h77
              have h80 : EE G z G z := «cn:congruencereflexive» G z
              have h81 : LT G z G D := ⟨z, h79, h80⟩
              have h82 : LT G z P Q := «lemma:lessthancongruence» G z G D P Q h81 h14
              have h83 : (z = G) ∨ (LT G z P Q) := Or.inr (h82)
              have h84 : IC z J := ⟨G, P, Q, h1, Or.inr (h82)⟩
              have h85 : ¬(ON z J) := «lemma:insidenoton» J G P Q z h1 h84 h13
              have h90 : NE z B := by
                intro h86
                have h87 : B = z := «lemma:equalitysymmetric» z B h86
                have h88 : ON z J := by subst h86; exact h6
                have h89 : ¬(ON z J) := h85
                exact h89 h88
              obtain ⟨Y, h91⟩ := «lemma:extension» z B z B h90 h90
              have h92 : BE z B Y := h91.1
              have h93 : OC Y J := «lemma:insideoutside» J G P Q z B Y h1 h13 h84 h6 h92
              have h94 : CA z Y J B := ⟨G, P, Q, h1, h6, h92, h84, h93⟩
              have h95 : CO E x z := «lemma:collinear5» E F E x z h10 h19 h9 h78
              have h96 : CO z B E := «lemma:collinear5» E x z B E h22 h95 h23 h25
              have h97 : CO z B x := «lemma:collinear5» E F z B x h10 h78 h26 h9
              have h98 : CO z B Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h92))))
              have h99 : CO E x Y := «lemma:collinear5» z B E x Y h90 h96 h97 h98
              have h100 : LC E x J := ⟨G, P, Q, z, Y, B, h1, h95, h99, h23, h94⟩
              have h101 : ¬(LC E x J) := h5.2.2.2.1
              exact h101 h100
            exact Classical.byContradiction hf
          exact h102
      exact h104
  exact h106

end Euclid
