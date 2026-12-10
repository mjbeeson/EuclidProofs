import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_Euclid4
import EuclidAuto.L_III_20D
import EuclidAuto.L_III_31A
import EuclidAuto.L_NChelper
import EuclidAuto.L_RTcongruence
import EuclidAuto.L_RTsymmetric
import EuclidAuto.L_acuteplusacute
import EuclidAuto.L_anglebisectorunique
import EuclidAuto.L_anglesumNC
import EuclidAuto.L_anglesumcongruence
import EuclidAuto.L_angletrichotomy2
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_collinearright
import EuclidAuto.L_doublesum
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_equaltorightisright
import EuclidAuto.L_extension
import EuclidAuto.L_layoff
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_supplementinequality
import EuclidAuto.L_supplements2
import EuclidAuto.Prop10
import EuclidAuto.Prop11
import EuclidAuto.Prop13
import EuclidAuto.Prop23
import EuclidAuto.PropIII_02
import EuclidAuto.PropIII_22
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.34» (J G P Q B K L N : 𝕄) (h1 : CI J G P Q) (h2 : ON B J) (h3 : NC K L N) :
    ∃ X Y, (ON X J) ∧ (ON Y J) ∧ (EA B X Y K L N) := by
  have h4 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h2
  have h5 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h2
  have h6 : NE P Q := «axiom:nocollapse» G B P Q h4 h5
  obtain ⟨b, h7⟩ := «lemma:extension» G B G B h4 h4
  obtain ⟨r, h9⟩ := «proposition:11» G B b (by bk)
  have h10 : NC G B r := «lemma:rightangleNC» G B r h9
  obtain ⟨X, Y, h224⟩ : ∃ X Y, (ON X J) ∧ (ON Y J) ∧ (EA B X Y K L N) := by
    have hor : (EA G B r K L N) ∨ (¬(EA G B r K L N)) := Classical.byCases (fun h : EA G B r K L N => Or.inl h) (fun h => Or.inr h)
    rcases hor with h12 | h48
    · have h15 : RR K L N := «lemma:equaltorightisright» G B r K L N h9 (by bk)
      have h18 : IC G J := ⟨G, P, Q, h1, Or.inl (show G = G by bk)⟩
      obtain ⟨i, Y, h20⟩ := «postulate:line-circle» J G P Q G B h1 h18 (by bk)
      obtain ⟨t, h23⟩ := «proposition:11» B G Y (by bk)
      have h24 : RR t G B := «lemma:8.2» B G t h23
      have h25 : NC B G t := «lemma:rightangleNC» B G t h23
      obtain ⟨j, X, h28⟩ := «postulate:line-circle» J G P Q G t h1 h18 (by bk)
      have h31 : CO t G X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE t G X by bk)))))
      have h34 : RR X G B := «lemma:collinearright» t G B X h24 h31 (by bk)
      have h35 : NC X G B := «lemma:rightangleNC» X G B h34
      have h38 : CO B G B := Or.inr (Or.inl (show B = B by bk))
      have h39 : CO B G Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B G Y by bk)))))
      have h41 : NC B Y X := «lemma:NChelper» B G X B Y (by bk) h38 h39 (by bk)
      have h44 : RR B X Y := «lemma:III.31A» J G P Q X B Y h1 (by bk) h2 (by bk) (by bk) (by bk) (by bk)
      have h45 : EA B X Y K L N := «lemma:Euclid4» B X Y K L N h44 h15
      exact ⟨X, Y, (show (ON X J) ∧ (ON Y J) ∧ (EA B X Y K L N) by bk)⟩
    · obtain ⟨X, Y, h222⟩ : ∃ X Y, (ON X J) ∧ (ON Y J) ∧ (EA B X Y K L N) := by
        have hor : (AO K L N G B r) ∨ (¬(AO K L N G B r)) := Classical.byCases (fun h : AO K L N G B r => Or.inl h) (fun h => Or.inr h)
        rcases hor with h50 | h111
        · have h52 : AC K L N := ⟨G, B, r, h9, (show AO K L N G B r by bk)⟩
          obtain ⟨u, v, w, h53⟩ := «lemma:acuteplusacute» K L N K L N h52 h52
          have h54 : NC u v w := «lemma:anglesumNC» K L N K L N u v w h53
          obtain ⟨c, y, h55⟩ := «proposition:23» G B u v w h4 h54
          have h59 : NC c G y := «lemma:equalanglesNC» u v w c G y (by bk)
          have h62 : RA G y B := «lemma:ray5» G B y (by bk)
          have h65 : RA G c c := «lemma:ray4» G c c (Or.inr (Or.inl (show c = c by bk))) (by bk)
          have h66 : EA u v w c G B := «lemma:equalangleshelper» u v w c G y c B (by bk) h65 h62
          obtain ⟨Y, h67⟩ := «lemma:layoff» G c P Q (by bk) h6
          have h70 : ON Y J := ⟨P, Q, G, h1, (show EE G Y P Q by bk), h6⟩
          have h73 : RA G B B := «lemma:ray4» G B B (Or.inr (Or.inl (show B = B by bk))) h4
          have h74 : EA u v w Y G B := «lemma:equalangleshelper» u v w c G B Y B h66 (by bk) h73
          have h76 : NC Y G B := «lemma:equalanglesNC» u v w Y G B h74
          have h79 : EA u v w B G Y := «lemma:equalanglestransitive» u v w Y G B B G Y h74 (by bk)
          have h80 : AS K L N K L N B G Y := «lemma:anglesumcongruence» K L N K L N u v w B G Y h53 h79
          have h81 : DA B G Y K L N := «lemma:doublesum» K L N B G Y h80
          obtain ⟨m, h84⟩ := «proposition:10» B Y (by bk)
          have h86 : IC m J := «proposition:III.02» J G P Q B Y m h1 h2 h70 (by bk)
          have h87 : CO B Y B := Or.inr (Or.inl (show B = B by bk))
          have h88 : CO B m Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B m Y by bk)))))
          have h92 : NC B m G := «lemma:NChelper» B Y G B m (by bk) h87 (by bk) (by bk)
          obtain ⟨z, h95⟩ := «lemma:extension» G m G m (by bk) (by bk)
          obtain ⟨i, X, h99⟩ := «postulate:line-circle» J G P Q m z h1 h86 (by bk)
          have h103 : RA m G X := ⟨z, (show BE z m X by bk), (show BE z m G by bk)⟩
          have h104 : SS G G B Y := «lemma:samesidereflexive» B Y G (by bk)
          have h105 : SS G X B Y := «lemma:sameside2» G G B Y m X h104 h88 h103
          have h106 : DA B G Y B X Y := «lemma:III.20D» J G P Q X B Y h1 (by bk) h2 h70 h105
          have h107 : EA K L N B X Y := «lemma:anglebisectorunique» B G Y K L N B X Y h81 h106
          exact ⟨X, Y, (show (ON X J) ∧ (ON Y J) ∧ (EA B X Y K L N) by bk)⟩
        · have h112 : AO G B r K L N := «lemma:angletrichotomy2» G B r K L N h10 h3 h48 h111
          obtain ⟨l, h114⟩ := «lemma:extension» K L K L (by bk) (by bk)
          have h119 : RA L N N := «lemma:ray4» L N N (Or.inr (Or.inl (show N = N by bk))) (by bk)
          have h120 : SU K L N N l := ⟨h119, (show BE K L l by bk)⟩
          have h124 : RA B r r := «lemma:ray4» B r r (Or.inr (Or.inl (show r = r by bk))) (by bk)
          have h125 : SU G B r r b := ⟨h124, (show BE G B b by bk)⟩
          have h126 : AO N L l r B b := «lemma:supplementinequality» K L N N l G B r r b h120 h125 h112
          have h127 : CO G B b := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G B b by bk)))))
          have h130 : RR b B r := «lemma:collinearright» G B r b h9 h127 (by bk)
          have h131 : RR r B b := «lemma:8.2» b B r h130
          have h132 : AC N L l := ⟨r, B, b, h131, h126⟩
          obtain ⟨u, v, w, h133⟩ := «lemma:acuteplusacute» N L l N L l h132 h132
          have h134 : NC u v w := «lemma:anglesumNC» N L l N L l u v w h133
          obtain ⟨c, y, h135⟩ := «proposition:23» G B u v w h4 h134
          have h139 : NC c G y := «lemma:equalanglesNC» u v w c G y (by bk)
          have h142 : RA G y B := «lemma:ray5» G B y (by bk)
          have h145 : RA G c c := «lemma:ray4» G c c (Or.inr (Or.inl (show c = c by bk))) (by bk)
          have h146 : EA u v w c G B := «lemma:equalangleshelper» u v w c G y c B (by bk) h145 h142
          obtain ⟨Y, h147⟩ := «lemma:layoff» G c P Q (by bk) h6
          have h150 : ON Y J := ⟨P, Q, G, h1, (show EE G Y P Q by bk), h6⟩
          have h153 : RA G B B := «lemma:ray4» G B B (Or.inr (Or.inl (show B = B by bk))) h4
          have h154 : EA u v w Y G B := «lemma:equalangleshelper» u v w c G B Y B h146 (by bk) h153
          have h156 : NC Y G B := «lemma:equalanglesNC» u v w Y G B h154
          have h159 : EA u v w B G Y := «lemma:equalanglestransitive» u v w Y G B B G Y h154 (by bk)
          have h160 : AS N L l N L l B G Y := «lemma:anglesumcongruence» N L l N L l u v w B G Y h133 h159
          have h161 : DA B G Y N L l := «lemma:doublesum» N L l B G Y h160
          obtain ⟨m, h164⟩ := «proposition:10» B Y (by bk)
          have h166 : IC m J := «proposition:III.02» J G P Q B Y m h1 h2 h150 (by bk)
          have h167 : CO B Y B := Or.inr (Or.inl (show B = B by bk))
          have h168 : CO B m Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B m Y by bk)))))
          have h172 : NC B m G := «lemma:NChelper» B Y G B m (by bk) h167 (by bk) (by bk)
          obtain ⟨z, h175⟩ := «lemma:extension» G m G m (by bk) (by bk)
          obtain ⟨i, a, h179⟩ := «postulate:line-circle» J G P Q m z h1 h166 (by bk)
          have h183 : RA m G a := ⟨z, (show BE z m a by bk), (show BE z m G by bk)⟩
          have h184 : SS G G B Y := «lemma:samesidereflexive» B Y G (by bk)
          have h185 : SS G a B Y := «lemma:sameside2» G G B Y m a h184 h168 h183
          have h186 : DA B G Y B a Y := «lemma:III.20D» J G P Q a B Y h1 (by bk) h2 h150 h185
          have h187 : EA N L l B a Y := «lemma:anglebisectorunique» B G Y N L l B a Y h161 h186
          have h190 : NC B a Y := «lemma:equalanglesNC» N L l B a Y (by bk)
          have h192 : NC B m a := «lemma:NChelper» B Y a B m (by bk) h167 (by bk) (by bk)
          obtain ⟨k, X, h195⟩ := «postulate:line-circle» J G P Q m a h1 h166 (by bk)
          have h198 : CR B Y a X := ⟨m, (show BE B m Y by bk), (show BE a m X by bk)⟩
          have h201 : RT B a Y B X Y := «proposition:III.22» J G P Q B a Y X h1 h2 (by bk) h150 (by bk) h198 (by bk) (by bk)
          have h202 : CO K L l := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K L l by bk)))))
          have h205 : CO L K L := Or.inr (Or.inl (show L = L by bk))
          have h209 : NC l L N := «lemma:NChelper» L K N l L (by bk) (by bk) h205 (by bk)
          have h211 : RT l L N N L K := «proposition:13» K L l N (by bk) (by bk)
          have h213 : RT N L l N L K := «lemma:RTcongruence» l L N N L K N L l h211 (by bk)
          have h214 : RT N L K N L l := «lemma:RTsymmetric» N L l N L K h213
          have h217 : RT K L N N L l := «lemma:RTcongruence» N L K N L l K L N h214 (by bk)
          have h218 : RT N L l K L N := «lemma:RTsymmetric» K L N N L l h217
          have h219 : EA B X Y K L N := («lemma:supplements2» B a Y B X Y N L l K L N h201 (by bk) h218).1
          exact ⟨X, Y, (show (ON X J) ∧ (ON Y J) ∧ (EA B X Y K L N) by bk)⟩
      exact ⟨X, Y, h222⟩
  exact ⟨X, Y, h224⟩

end Euclid
