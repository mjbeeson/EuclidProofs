import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_Euclid4
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_acuteplusacute
import EuclidLean.L_angleorderNC
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_anglesofrightareacute
import EuclidLean.L_angletrichotomy
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_fivehelper
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.Prop13

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:footonray» (G A M L : 𝕄) (h1 : PA G A M L A) (h2 : AC G M L) :
    RA M L A := by
  obtain ⟨x, h3⟩ := id h1
  have h4 : CO M L A := h3.2.1
  have h5 : CO M L x := h3.2.2.1
  have h6 : RR x A G := h3.2.2.2
  have h7 : NC x A G := «lemma:rightangleNC» x A G h6
  have h8 : NE x A := («lemma:NCdistinct» x A G h7).1
  obtain ⟨s, t, u, h9⟩ := id h2
  have h10 : RR s t u := h9.1
  have h11 : AO G M L s t u := h9.2
  have h12 : NC G M L := («lemma:angleorderNC» G M L s t u h11).1
  have h13 : NE M L := («lemma:NCdistinct» G M L h12).2.1
  have h14 : CO L M x := («lemma:collinearorder» M L x h5).1
  have h15 : CO L M A := («lemma:collinearorder» M L A h4).1
  have h16 : M = M := «cn:equalityreflexive» M
  have h17 : CO M L M := Or.inr (Or.inl h16)
  have h18 : L = L := «cn:equalityreflexive» L
  have h19 : CO M L L := Or.inr (Or.inr (Or.inl h18))
  have h20 : CO x A M := «lemma:collinear5» M L x A M h13 h5 h4 h17
  have h21 : CO x A L := «lemma:collinear5» M L x A L h13 h5 h4 h19
  have h22 : (M = L) ∨ (M = A) ∨ (L = A) ∨ (BE L M A) ∨ (BE M L A) ∨ (BE M A L) := h4
  have h72 : RA M L A := by
    rcases h22 with h24 | h29 | h45 | h50 | h64 | h68
    · have h27 : RA M L A := by
        have hf : (¬(RA M L A)) → False := by
          intro h25
          have h26 : NE M L := h13
          exact h26 h24
        exact Classical.byContradiction hf
      exact h27
    · have h43 : RA M L A := by
        have hf : (¬(RA M L A)) → False := by
          intro h30
          have h31 : A = M := «lemma:equalitysymmetric» M A h29
          have h32 : RR x M G := by subst h29; exact h6
          have h33 : CO x M L := by subst h29; exact h21
          have h34 : NE L M := «lemma:inequalitysymmetric» M L h13
          have h35 : RR L M G := «lemma:collinearright» x M G L h32 h33 h34
          have h36 : RR G M L := «lemma:8.2» L M G h35
          obtain ⟨g, h, i, h37⟩ := id h2
          have h38 : RR g h i := h37.1
          have h39 : AO G M L g h i := h37.2
          have h40 : EA G M L g h i := «lemma:Euclid4» G M L g h i h36 h38
          have h41 : AO G M L G M L := «lemma:angleorderrespectscongruence» G M L g h i G M L h39 h40
          have h42 : ¬(AO G M L G M L) := «lemma:angletrichotomy» G M L G M L h41
          exact h42 h41
        exact Classical.byContradiction hf
      exact h43
    · have h46 : A = L := «lemma:equalitysymmetric» L A h45
      have h47 : (BE M A L) ∨ (A = L) ∨ (BE M L A) := Or.inr (Or.inl h46)
      have h48 : RA M L A := «lemma:ray4» M A L (Or.inr (Or.inl h46)) h13
      exact h48
    · have h62 : RA M L A := by
        have hf : (¬(RA M L A)) → False := by
          intro h51
          have h52 : NE M A := («lemma:betweennotequal» L M A h50).1
          have h53 : NE A M := «lemma:inequalitysymmetric» M A h52
          have h54 : RR M A G := «lemma:collinearright» x A G M h6 h20 h52
          have h55 : AC A M G := («lemma:anglesofrightareacute» M A G h54).1
          have h56 : NC M A G := «lemma:rightangleNC» M A G h54
          have h57 : NC G M A := («lemma:NCorder» M A G h56).2.2.1
          have h58 : RT A M G G M L := «proposition:13» L M A G h50 h57
          obtain ⟨g, h, i, h59⟩ := «lemma:acuteplusacute» A M G G M L h55 h2
          have h60 : AO G M L G M L := «lemma:fivehelper» A M G G M L g h i G M L h59 h58
          have h61 : ¬(AO G M L G M L) := «lemma:angletrichotomy» G M L G M L h60
          exact h61 h60
        exact Classical.byContradiction hf
      exact h62
    · have h65 : (BE M A L) ∨ (A = L) ∨ (BE M L A) := Or.inr (Or.inr (h64))
      have h66 : RA M L A := «lemma:ray4» M A L (Or.inr (Or.inr (h64))) h13
      exact h66
    · have h69 : (BE M A L) ∨ (A = L) ∨ (BE M L A) := Or.inl h68
      have h70 : RA M L A := «lemma:ray4» M A L (Or.inl h68) h13
      exact h70
  exact h72

end Euclid
