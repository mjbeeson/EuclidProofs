import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_Euclid4
import EuclidAuto.L_acuteplusacute
import EuclidAuto.L_angleorderNC
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_anglesofrightareacute
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearright
import EuclidAuto.L_fivehelper
import EuclidAuto.L_rightangleNC
import EuclidAuto.Prop13
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:footbetween» (G A M L : 𝕄) (h1 : PA G A M L A) (h2 : AC G M L) (h3 : AC G L M) :
    BE M A L := by
  obtain ⟨x, h4⟩ := id h1
  have h8 : NC x A G := «lemma:rightangleNC» x A G (by bk)
  obtain ⟨s, t, u, h10⟩ := id h2
  have h13 : NC G M L := («lemma:angleorderNC» G M L s t u (by bk)).1
  have h18 : CO M L M := Or.inr (Or.inl (show M = M by bk))
  have h20 : CO M L L := Or.inr (Or.inr (Or.inl (show L = L by bk)))
  have h21 : CO x A M := «lemma:collinear5» M L x A M (by bk) (by bk) (by bk) h18
  have h22 : CO x A L := «lemma:collinear5» M L x A L (by bk) (by bk) (by bk) h20
  have h23 : (M = L) ∨ (M = A) ∨ (L = A) ∨ (BE L M A) ∨ (BE M L A) ∨ (BE M A L) := (show CO M L A by bk)
  have h92 : BE M A L := by
    rcases h23 with h25 | h30 | h46 | h62 | h76 | h90
    · have h28 : BE M A L := by
        have hf : (¬(BE M A L)) → False := by
          intro h26
          exact (show NE M L by bk) h25
        exact Classical.byContradiction hf
      exact h28
    · have h44 : BE M A L := by
        have hf : (¬(BE M A L)) → False := by
          intro h31
          have h33 : RR x M G := by have hr := (show RR x A G by bk); subst h30; exact hr
          have h34 : CO x M L := by subst h30; exact h22
          have h36 : RR L M G := «lemma:collinearright» x M G L h33 h34 (by bk)
          have h37 : RR G M L := «lemma:8.2» L M G h36
          obtain ⟨g, h, i, h38⟩ := id h2
          have h41 : EA G M L g h i := «lemma:Euclid4» G M L g h i h37 (by bk)
          have h42 : AO G M L G M L := «lemma:angleorderrespectscongruence» G M L g h i G M L (by bk) h41
          have h43 : ¬(AO G M L G M L) := «lemma:angletrichotomy» G M L G M L h42
          exact h43 h42
        exact Classical.byContradiction hf
      exact h44
    · have h60 : BE M A L := by
        have hf : (¬(BE M A L)) → False := by
          intro h47
          have h49 : RR x L G := by have hr := (show RR x A G by bk); subst h46; exact hr
          have h50 : CO x L M := by subst h46; exact h21
          have h52 : RR M L G := «lemma:collinearright» x L G M h49 h50 (by bk)
          have h53 : RR G L M := «lemma:8.2» M L G h52
          obtain ⟨g, h, i, h54⟩ := id h3
          have h57 : EA G L M g h i := «lemma:Euclid4» G L M g h i h53 (by bk)
          have h58 : AO G L M G L M := «lemma:angleorderrespectscongruence» G L M g h i G L M (by bk) h57
          have h59 : ¬(AO G L M G L M) := «lemma:angletrichotomy» G L M G L M h58
          exact h59 h58
        exact Classical.byContradiction hf
      exact h60
    · have h74 : BE M A L := by
        have hf : (¬(BE M A L)) → False := by
          intro h63
          have h66 : RR M A G := «lemma:collinearright» x A G M (by bk) h21 (by bk)
          have h67 : AC A M G := («lemma:anglesofrightareacute» M A G h66).1
          have h68 : NC M A G := «lemma:rightangleNC» M A G h66
          have h70 : RT A M G G M L := «proposition:13» L M A G h62 (by bk)
          obtain ⟨g, h, i, h71⟩ := «lemma:acuteplusacute» A M G G M L h67 h2
          have h72 : AO G M L G M L := «lemma:fivehelper» A M G G M L g h i G M L h71 h70
          have h73 : ¬(AO G M L G M L) := «lemma:angletrichotomy» G M L G M L h72
          exact h73 h72
        exact Classical.byContradiction hf
      exact h74
    · have h88 : BE M A L := by
        have hf : (¬(BE M A L)) → False := by
          intro h77
          have h80 : RR L A G := «lemma:collinearright» x A G L (by bk) h22 (by bk)
          have h81 : AC A L G := («lemma:anglesofrightareacute» L A G h80).1
          have h82 : NC L A G := «lemma:rightangleNC» L A G h80
          have h84 : RT A L G G L M := «proposition:13» M L A G h76 (by bk)
          obtain ⟨g, h, i, h85⟩ := «lemma:acuteplusacute» A L G G L M h81 h3
          have h86 : AO G L M G L M := «lemma:fivehelper» A L G G L M g h i G L M h85 h84
          have h87 : ¬(AO G L M G L M) := «lemma:angletrichotomy» G L M G L M h86
          exact h87 h86
        exact Classical.byContradiction hf
      exact h88
    · exact h90
  exact h92

end Euclid
