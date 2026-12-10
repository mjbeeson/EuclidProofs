import EuclidLean.Basic
import EuclidLean.L_Euclid4
import EuclidLean.L_III_02converse
import EuclidLean.L_III_31A
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_centernotoncircle
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_lessthancongruence
import EuclidLean.L_trichotomy2
import EuclidLean.Prop20

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.28C» (J G P Q M H B C K E F L : 𝕄) (h1 : CI J G P Q) (h2 : CI M H P Q) (h3 : ON B J) (h4 : ON C J) (h5 : ON K J) (h6 : ON E M) (h7 : ON F M) (h8 : ON L M) (h9 : EE B C E F) (h10 : CO B C G) (h11 : NC B C K) (h12 : NC E F L) :
    ES B K C E L F := by
  have h13 : NE B C := («lemma:NCdistinct» B C K h11).1
  have h14 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h3
  have h15 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h3
  have h16 : NE P Q := «axiom:nocollapse» G B P Q h14 h15
  have h17 : G = G := «cn:equalityreflexive» G
  have h18 : (G = G) ∨ (LT G G P Q) := Or.inl h17
  have h19 : IC G J := ⟨G, P, Q, h1, Or.inl h17⟩
  have h20 : BE B G C := «lemma:III.02converse» J G P Q B C G h1 h16 h3 h4 h13 h10 h19
  have h21 : NC B K C := («lemma:NCorder» B C K h11).2.2.2.1
  have h22 : NE K B := («lemma:NCdistinct» B K C h21).2.2.2.1
  have h23 : NE K C := («lemma:NCdistinct» B K C h21).2.1
  have h24 : RR B K C := «lemma:III.31A» J G P Q K B C h1 h5 h3 h4 h20 h22 h23
  have h25 : EE G C P Q := «axiom:circle-center-radius» J G P Q C h1 h4
  have h26 : EE H E P Q := «axiom:circle-center-radius» M H P Q E h2 h6
  have h27 : EE H F P Q := «axiom:circle-center-radius» M H P Q F h2 h7
  have h28 : EE P Q H E := «lemma:congruencesymmetric» H E P Q h26
  have h29 : EE G B H E := «lemma:congruencetransitive» G B P Q H E h15 h28
  have h30 : EE P Q H F := «lemma:congruencesymmetric» H F P Q h27
  have h31 : EE G C H F := «lemma:congruencetransitive» G C P Q H F h25 h30
  have h32 : EE B G E H := («lemma:congruenceflip» G B H E h29).1
  have h48 : CO E F H := by
    have hf : (NC E F H) → False := by
      intro h33
      have h34 : NC H E F := («lemma:NCorder» E F H h33).2.2.1
      have h35 : TR H E F := h34
      have h36 : TG E H H F E F := «proposition:20» H E F h35
      obtain ⟨x, h37⟩ := id h36
      have h38 : BE E H x := h37.1
      have h39 : EE H x H F := h37.2.1
      have h40 : LT E F E x := h37.2.2
      have h41 : EE H F H x := «lemma:congruencesymmetric» H x H F h39
      have h42 : EE G C H x := «lemma:congruencetransitive» G C H F H x h31 h41
      have h43 : EE B C E x := «cn:sumofparts» B G E H C x h32 h42 h20 h38
      have h44 : EE E x B C := «lemma:congruencesymmetric» B C E x h43
      have h45 : LT E F B C := «lemma:lessthancongruence» E F E x B C h40 h44
      have h46 : LT E F E F := «lemma:lessthancongruence» E F B C E F h45 h9
      have h47 : ¬(LT E F E F) := «lemma:trichotomy2» E F E F h46
      exact h47 h46
    exact co_of_not_nc hf
  have h49 : NE H E := «lemma:centernotoncircle» M H P Q E h2 h6
  have h50 : H = H := «cn:equalityreflexive» H
  have h51 : (H = H) ∨ (LT H H P Q) := Or.inl h50
  have h52 : IC H M := ⟨H, P, Q, h2, Or.inl h50⟩
  have h53 : NE E F := («lemma:NCdistinct» E F L h12).1
  have h54 : BE E H F := «lemma:III.02converse» M H P Q E F H h2 h16 h6 h7 h53 h48 h52
  have h55 : NC E L F := («lemma:NCorder» E F L h12).2.2.2.1
  have h56 : NE L E := («lemma:NCdistinct» E L F h55).2.2.2.1
  have h57 : NE L F := («lemma:NCdistinct» E L F h55).2.1
  have h58 : RR E L F := «lemma:III.31A» M H P Q L E F h2 h8 h6 h7 h54 h56 h57
  have h59 : EA B K C E L F := «lemma:Euclid4» B K C E L F h24 h58
  have h60 : EE P Q P Q := «cn:congruencereflexive» P Q
  have h61 : ES B K C E L F := ⟨J, G, P, Q, M, H, P, Q, h1, h3, h5, h4, h2, h6, h8, h7, h60, h9, h59⟩
  exact h61

end Euclid
