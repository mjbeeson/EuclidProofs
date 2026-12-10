import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_8_2
import EuclidLean.L_NCdistinct
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearmidpoint
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_legsmallerhypotenuse
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_rightangleNC
import EuclidLean.L_trichotomy2
import EuclidLean.Prop11

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:centerunique» (J F P Q G p q : 𝕄) (h1 : CI J F P Q) (h2 : CI J G p q) :
    F = G := by
  have h66 : F = G := by
    have hf : (NE F G) → False := by
      intro h3
      have h4 : NE G F := «lemma:inequalitysymmetric» F G h3
      have h5 : F = F := «cn:equalityreflexive» F
      have h6 : IC F J := ⟨F, P, Q, h1, Or.inl h5⟩
      obtain ⟨B, A, h7⟩ := «postulate:line-circle» J G p q F G h2 h6 h4
      have h8 : CO G F B := h7.1
      have h9 : BE G F A := h7.2.1
      have h10 : ON B J := h7.2.2.1
      have h11 : ON A J := h7.2.2.2.1
      have h12 : BE B F A := h7.2.2.2.2
      have h13 : BE A F B := «axiom:betweennesssymmetry» B F A h12
      obtain ⟨H, h14⟩ := «proposition:11» A F B h13
      have h15 : NC A F H := «lemma:rightangleNC» A F H h14
      have h16 : NE H F := («lemma:NCdistinct» A F H h15).2.2.2.2.1
      have h17 : F = F := «cn:equalityreflexive» F
      have h18 : IC F J := ⟨F, P, Q, h1, Or.inl h17⟩
      obtain ⟨C, E, h19⟩ := «postulate:line-circle» J G p q F H h2 h18 h16
      have h20 : CO H F C := h19.1
      have h21 : BE H F E := h19.2.1
      have h22 : ON C J := h19.2.2.1
      have h23 : ON E J := h19.2.2.2.1
      have h24 : BE C F E := h19.2.2.2.2
      have h25 : EE F C P Q := «axiom:circle-center-radius» J F P Q C h1 h22
      have h26 : EE F E P Q := «axiom:circle-center-radius» J F P Q E h1 h23
      have h27 : EE P Q F E := «lemma:congruencesymmetric» F E P Q h26
      have h28 : EE F C F E := «lemma:congruencetransitive» F C P Q F E h25 h27
      have h29 : EE C F E F := («lemma:congruenceflip» F C F E h28).1
      have h30 : BE A F G := «axiom:betweennesssymmetry» G F A h9
      have h31 : EE G C p q := «axiom:circle-center-radius» J G p q C h2 h22
      have h32 : EE G E p q := «axiom:circle-center-radius» J G p q E h2 h23
      have h33 : EE p q G E := «lemma:congruencesymmetric» G E p q h32
      have h34 : EE G C G E := «lemma:congruencetransitive» G C p q G E h31 h33
      have h35 : EE C G E G := («lemma:congruenceflip» G C G E h34).1
      have h36 : RR C F G := ⟨E, h24, h29, h35, h3⟩
      have h37 : RR G F C := «lemma:8.2» C F G h36
      have h38 : LT F C G C := («lemma:legsmallerhypotenuse» G F C h37).2
      have h39 : EE F C P Q := «axiom:circle-center-radius» J F P Q C h1 h22
      have h40 : LT P Q G C := «lemma:lessthancongruence2» F C G C P Q h38 h39
      have h41 : LT P Q p q := «lemma:lessthancongruence» P Q G C p q h40 h31
      have h42 : EE F B P Q := «axiom:circle-center-radius» J F P Q B h1 h10
      have h43 : EE G B p q := «axiom:circle-center-radius» J G p q B h2 h10
      have h44 : EE B G p q := («lemma:congruenceflip» G B p q h43).2.1
      have h45 : EE B F P Q := («lemma:congruenceflip» F B P Q h42).2.1
      have h46 : EE G A p q := «axiom:circle-center-radius» J G p q A h2 h11
      have h47 : EE p q G A := «lemma:congruencesymmetric» G A p q h46
      have h48 : EE B G G A := «lemma:congruencetransitive» B G p q G A h44 h47
      have h49 : EE G A B G := «lemma:congruencesymmetric» B G G A h48
      have h50 : EE A G G B := («lemma:congruenceflip» G A B G h49).1
      have h51 : CO F G B := («lemma:collinearorder» G F B h8).1
      have h52 : CO A F G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h30))))
      have h53 : CO F G A := («lemma:collinearorder» A F G h52).2.1
      have h54 : CO G B A := «lemma:collinear4» F G B A h51 h53 h3
      have h55 : CO A B G := («lemma:collinearorder» G B A h54).2.2.2.2
      have h56 : NE A B := («lemma:betweennotequal» A F B h13).2.2
      have h57 : MI A G B := («lemma:collinearmidpoint» A B G h55 h56 h50).2
      have h58 : BE A G B := h57.1
      have h59 : BE F G B := «lemma:3.6a» A F G B h30 h58
      have h60 : BE B G F := «axiom:betweennesssymmetry» F G B h59
      have h61 : EE B G B G := «cn:congruencereflexive» B G
      have h62 : LT B G B F := ⟨G, h60, h61⟩
      have h63 : LT p q B F := «lemma:lessthancongruence2» B G B F p q h62 h44
      have h64 : LT p q P Q := «lemma:lessthancongruence» p q B F P Q h63 h45
      have h65 : ¬(LT P Q p q) := «lemma:trichotomy2» p q P Q h64
      exact h65 h41
    exact Classical.byContradiction hf
  exact h66

end Euclid
