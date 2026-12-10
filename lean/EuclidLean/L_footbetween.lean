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
import EuclidLean.L_rightangleNC
import EuclidLean.Prop13

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:footbetween» (G A M L : 𝕄) (h1 : PA G A M L A) (h2 : AC G M L) (h3 : AC G L M) :
    BE M A L := by
  obtain ⟨x, h4⟩ := id h1
  have h5 : CO M L A := h4.2.1
  have h6 : CO M L x := h4.2.2.1
  have h7 : RR x A G := h4.2.2.2
  have h8 : NC x A G := «lemma:rightangleNC» x A G h7
  have h9 : NE x A := («lemma:NCdistinct» x A G h8).1
  obtain ⟨s, t, u, h10⟩ := id h2
  have h11 : RR s t u := h10.1
  have h12 : AO G M L s t u := h10.2
  have h13 : NC G M L := («lemma:angleorderNC» G M L s t u h12).1
  have h14 : NE M L := («lemma:NCdistinct» G M L h13).2.1
  have h15 : CO L M x := («lemma:collinearorder» M L x h6).1
  have h16 : CO L M A := («lemma:collinearorder» M L A h5).1
  have h17 : M = M := «cn:equalityreflexive» M
  have h18 : CO M L M := Or.inr (Or.inl h17)
  have h19 : L = L := «cn:equalityreflexive» L
  have h20 : CO M L L := Or.inr (Or.inr (Or.inl h19))
  have h21 : CO x A M := «lemma:collinear5» M L x A M h14 h6 h5 h18
  have h22 : CO x A L := «lemma:collinear5» M L x A L h14 h6 h5 h20
  have h23 : (M = L) ∨ (M = A) ∨ (L = A) ∨ (BE L M A) ∨ (BE M L A) ∨ (BE M A L) := h5
  have h92 : BE M A L := by
    rcases h23 with h25 | h30 | h46 | h62 | h76 | h90
    · have h28 : BE M A L := by
        have hf : (¬(BE M A L)) → False := by
          intro h26
          have h27 : NE M L := h14
          exact h27 h25
        exact Classical.byContradiction hf
      exact h28
    · have h44 : BE M A L := by
        have hf : (¬(BE M A L)) → False := by
          intro h31
          have h32 : A = M := «lemma:equalitysymmetric» M A h30
          have h33 : RR x M G := by subst h30; exact h7
          have h34 : CO x M L := by subst h30; exact h22
          have h35 : NE L M := «lemma:inequalitysymmetric» M L h14
          have h36 : RR L M G := «lemma:collinearright» x M G L h33 h34 h35
          have h37 : RR G M L := «lemma:8.2» L M G h36
          obtain ⟨g, h, i, h38⟩ := id h2
          have h39 : RR g h i := h38.1
          have h40 : AO G M L g h i := h38.2
          have h41 : EA G M L g h i := «lemma:Euclid4» G M L g h i h37 h39
          have h42 : AO G M L G M L := «lemma:angleorderrespectscongruence» G M L g h i G M L h40 h41
          have h43 : ¬(AO G M L G M L) := «lemma:angletrichotomy» G M L G M L h42
          exact h43 h42
        exact Classical.byContradiction hf
      exact h44
    · have h60 : BE M A L := by
        have hf : (¬(BE M A L)) → False := by
          intro h47
          have h48 : A = L := «lemma:equalitysymmetric» L A h46
          have h49 : RR x L G := by subst h46; exact h7
          have h50 : CO x L M := by subst h46; exact h21
          have h51 : NE M L := h14
          have h52 : RR M L G := «lemma:collinearright» x L G M h49 h50 h51
          have h53 : RR G L M := «lemma:8.2» M L G h52
          obtain ⟨g, h, i, h54⟩ := id h3
          have h55 : RR g h i := h54.1
          have h56 : AO G L M g h i := h54.2
          have h57 : EA G L M g h i := «lemma:Euclid4» G L M g h i h53 h55
          have h58 : AO G L M G L M := «lemma:angleorderrespectscongruence» G L M g h i G L M h56 h57
          have h59 : ¬(AO G L M G L M) := «lemma:angletrichotomy» G L M G L M h58
          exact h59 h58
        exact Classical.byContradiction hf
      exact h60
    · have h74 : BE M A L := by
        have hf : (¬(BE M A L)) → False := by
          intro h63
          have h64 : NE M A := («lemma:betweennotequal» L M A h62).1
          have h65 : NE A M := «lemma:inequalitysymmetric» M A h64
          have h66 : RR M A G := «lemma:collinearright» x A G M h7 h21 h64
          have h67 : AC A M G := («lemma:anglesofrightareacute» M A G h66).1
          have h68 : NC M A G := «lemma:rightangleNC» M A G h66
          have h69 : NC G M A := («lemma:NCorder» M A G h68).2.2.1
          have h70 : RT A M G G M L := «proposition:13» L M A G h62 h69
          obtain ⟨g, h, i, h71⟩ := «lemma:acuteplusacute» A M G G M L h67 h2
          have h72 : AO G M L G M L := «lemma:fivehelper» A M G G M L g h i G M L h71 h70
          have h73 : ¬(AO G M L G M L) := «lemma:angletrichotomy» G M L G M L h72
          exact h73 h72
        exact Classical.byContradiction hf
      exact h74
    · have h88 : BE M A L := by
        have hf : (¬(BE M A L)) → False := by
          intro h77
          have h78 : NE L A := («lemma:betweennotequal» M L A h76).1
          have h79 : NE A L := «lemma:inequalitysymmetric» L A h78
          have h80 : RR L A G := «lemma:collinearright» x A G L h7 h22 h78
          have h81 : AC A L G := («lemma:anglesofrightareacute» L A G h80).1
          have h82 : NC L A G := «lemma:rightangleNC» L A G h80
          have h83 : NC G L A := («lemma:NCorder» L A G h82).2.2.1
          have h84 : RT A L G G L M := «proposition:13» M L A G h76 h83
          obtain ⟨g, h, i, h85⟩ := «lemma:acuteplusacute» A L G G L M h81 h3
          have h86 : AO G L M G L M := «lemma:fivehelper» A L G G L M g h i G L M h85 h84
          have h87 : ¬(AO G L M G L M) := «lemma:angletrichotomy» G L M G L M h86
          exact h87 h86
        exact Classical.byContradiction hf
      exact h88
    · exact h90
  exact h92

end Euclid
