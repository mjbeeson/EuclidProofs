import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_III_16C
import EuclidAuto.L_IV_2A
import EuclidAuto.L_NChelper
import EuclidAuto.L_RTcongruence
import EuclidAuto.L_RTsymmetric
import EuclidAuto.L_angleaddition
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_collinearright
import EuclidAuto.L_crossbar2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_fivehelper
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidecollinear
import EuclidAuto.L_samesideflip
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_samesidetransitive
import EuclidAuto.L_supplements
import EuclidAuto.Prop10
import EuclidAuto.Prop11
import EuclidAuto.Prop13
import EuclidAuto.Prop23C
import EuclidAuto.Prop32
import EuclidAuto.PropIII_02
import EuclidAuto.PropIII_32
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.2» (J G P Q A D E F : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : NC D E F) :
    ∃ X Y, (ON X J) ∧ (ON Y J) ∧ (EA A X Y D E F) ∧ (EA A Y X D F E) ∧ (EA X A Y E D F) := by
  have h4 : NE G A := «lemma:centernotoncircle» J G P Q A h1 h2
  have h5 : EE G A P Q := «axiom:circle-center-radius» J G P Q A h1 h2
  have h6 : NE P Q := «axiom:nocollapse» G A P Q h4 h5
  obtain ⟨a, h7⟩ := «lemma:extension» G A G A h4 h4
  obtain ⟨h, h9⟩ := «proposition:11» G A a (by bk)
  have h10 : NC G A h := «lemma:rightangleNC» G A h h9
  obtain ⟨g, h13⟩ := «lemma:extension» h A h A (by bk) (by bk)
  have h16 : RR h A G := «lemma:8.2» G A h h9
  have h17 : CO h A g := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE h A g by bk)))))
  have h20 : RR g A G := «lemma:collinearright» h A G g h16 h17 (by bk)
  have h21 : TA h g J A := «lemma:III.16C» J G P Q A h g h1 h2 (by bk) h16
  have h22 : TA g h J A := «lemma:III.16C» J G P Q A g h h1 h2 (by bk) h20
  have h25 : CO h A h := Or.inr (Or.inl (show h = h by bk))
  have h27 : NC h g G := «lemma:NChelper» h A G h g (by bk) h25 h17 (by bk)
  have h30 : NC g A G := «lemma:rightangleNC» g A G h20
  obtain ⟨c, k, h34⟩ := «proposition:23C» A h D E F G (by bk) h3 (by bk)
  have h39 : NC c A k := «lemma:equalanglesNC» D E F c A k (by bk)
  have h43 : RA A c c := «lemma:ray4» A c c (Or.inr (Or.inl (show c = c by bk))) (by bk)
  have h44 : RA A k h := «lemma:ray5» A h k (by bk)
  have h45 : EA D E F c A h := «lemma:equalangleshelper» D E F c A k c h (by bk) h43 h44
  have h46 : SS c G h A := «lemma:samesideflip» c G A h (by bk)
  have h47 : SS c G h g := «lemma:samesidecollinear» c G h A g h46 h17 (by bk)
  obtain ⟨Y, h48⟩ := «lemma:IV.2A» J G P Q h g A c h1 h21 h47
  obtain ⟨b, l, h52⟩ := «proposition:23C» A g D F E G (by bk) (by bk) (by bk)
  have h57 : NC b A l := «lemma:equalanglesNC» D F E b A l (by bk)
  have h61 : RA A b b := «lemma:ray4» A b b (Or.inr (Or.inl (show b = b by bk))) (by bk)
  have h62 : RA A l g := «lemma:ray5» A g l (by bk)
  have h63 : EA D F E b A g := «lemma:equalangleshelper» D F E b A l b g (by bk) h61 h62
  have h64 : SS b G g A := «lemma:samesideflip» b G A g (by bk)
  have h67 : SS b G g h := «lemma:samesidecollinear» b G g A h h64 (by bk) (by bk)
  obtain ⟨X, h68⟩ := «lemma:IV.2A» J G P Q g h A b h1 h22 h67
  have h71 : SS b G h g := «lemma:samesideflip» b G g h h67
  have h73 : SS c b h g := «lemma:samesidetransitive» c G h g b h47 (by bk)
  have h76 : RA A h h := «lemma:ray4» A h h (Or.inr (Or.inl (show h = h by bk))) (by bk)
  have h78 : SS G Y h g := «lemma:sameside2» G c h g A Y (by bk) h17 (by bk)
  have h82 : RA A g g := «lemma:ray4» A g g (Or.inr (Or.inl (show g = g by bk))) (by bk)
  have h84 : SS G X g h := «lemma:sameside2» G b g h A X (by bk) (by bk) (by bk)
  have h85 : SS G X h g := «lemma:samesideflip» G X g h h84
  have h87 : SS X Y h g := «lemma:samesidetransitive» X G h g Y (by bk) h78
  have h89 : SS Y X g h := «lemma:samesideflip» Y X h g (by bk)
  have h90 : EA D E F Y A h := «lemma:equalangleshelper» D E F c A h Y h h45 (by bk) h76
  have h91 : NC Y A h := «lemma:equalanglesNC» D E F Y A h h90
  have h95 : EA h A Y D E F := «lemma:equalanglestransitive» h A Y Y A h D E F (by bk) (by bk)
  have h97 : EA D F E X A g := «lemma:equalangleshelper» D F E b A g X g h63 (by bk) h82
  have h98 : NC X A g := «lemma:equalanglesNC» D F E X A g h97
  have h102 : EA g A X D F E := «lemma:equalanglestransitive» g A X X A g D F E (by bk) (by bk)
  obtain ⟨u, s, t, h104⟩ := (show SS Y X h g by bk)
  have h108 : CO h g g := Or.inr (Or.inr (Or.inl (show g = g by bk)))
  have h109 : NC A g Y := «lemma:NChelper» h g Y A g (by bk) (by bk) h108 (by bk)
  have h111 : RT g A Y Y A h := «proposition:13» h A g Y (by bk) (by bk)
  have h112 : RT Y A h g A Y := «lemma:RTsymmetric» g A Y Y A h h111
  have h113 : RT D E F g A Y := «lemma:RTcongruence» Y A h g A Y D E F h112 (by bk)
  obtain ⟨q, h115⟩ := «lemma:extension» F D F D (by bk) (by bk)
  have h118 : TR E F D := (show NC E F D by bk)
  have h119 : AS D E F E F D E D q := «proposition:32» E F D q h118 (by bk)
  have h120 : AO E F D g A Y := «lemma:fivehelper» D E F E F D E D q g A Y h119 h113
  have h123 : AO D F E g A Y := «lemma:angleorderrespectscongruence2» E F D g A Y D F E h120 (by bk)
  have h124 : AO g A X g A Y := «lemma:angleorderrespectscongruence2» D F E g A Y g A X h123 h102
  have h125 : SS X Y g h := «lemma:samesideflip» X Y h g h87
  have h127 : SS X Y g A := «lemma:samesidecollinear» X Y g h A h125 (by bk) (by bk)
  have h128 : SS X Y A g := «lemma:samesideflip» X Y g A h127
  have h130 : RA A g g := «lemma:ray4» A g g (Or.inr (Or.inl (show g = g by bk))) (by bk)
  have h134 : RA A Y Y := «lemma:ray4» A Y Y (Or.inr (Or.inl (show Y = Y by bk))) (by bk)
  obtain ⟨w, h135⟩ := «lemma:crossbar2» g A X Y g Y h124 h128 h130 h134
  have h139 : SS g g A Y := «lemma:samesidereflexive» A Y g (by bk)
  have h140 : CO A Y Y := Or.inr (Or.inr (Or.inl (show Y = Y by bk)))
  have h143 : RA Y g w := «lemma:ray4» Y w g (Or.inl (show BE Y w g by bk)) (by bk)
  have h144 : SS g w A Y := «lemma:sameside2» g g A Y Y w h139 h140 h143
  obtain ⟨z, x, y, h145⟩ := id h144
  have h147 : SS w w A Y := «lemma:samesidereflexive» A Y w (by bk)
  have h149 : CO A A Y := Or.inl (show A = A by bk)
  have h150 : RA A w X := «lemma:ray5» A X w (by bk)
  have h151 : SS w X A Y := «lemma:sameside2» w w A Y A X h147 h149 h150
  have h154 : SS X g A Y := «lemma:samesidetransitive» X w A Y g (by bk) (by bk)
  have h155 : CO A Y A := Or.inr (Or.inl (show A = A by bk))
  have h156 : OS g A Y h := ⟨A, (show BE g A h by bk), h155, (show NC A Y g by bk)⟩
  have h157 : OS X A Y h := «lemma:planeseparation» X g A Y h h154 h156
  obtain ⟨m, h158⟩ := «proposition:10» A Y (by bk)
  have h160 : IC m J := «proposition:III.02» J G P Q A Y m h1 h2 (by bk) (by bk)
  have h161 : CO A m Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A m Y by bk)))))
  have h164 : NC A m g := «lemma:NChelper» A Y g A m (by bk) h155 (by bk) (by bk)
  obtain ⟨i, Z, h167⟩ := «postulate:line-circle» J G P Q m g h1 h160 (by bk)
  have h170 : OS g A Y Z := ⟨m, (show BE g m Z by bk), (show CO A Y m by bk), (show NC A Y g by bk)⟩
  have h171 : OS Z A Y g := «lemma:oppositesidesymmetric» g A Y Z h170
  have h173 : EA h A Y A X Y := («proposition:III.32» J G P Q g h A Y X Z h1 h22 (by bk) (by bk) (by bk) (by bk) h157 (by bk) h171).1
  have h175 : EA A X Y D E F := «lemma:equalanglestransitive» A X Y h A Y D E F (by bk) h95
  obtain ⟨e, o, p, h176⟩ := id h125
  have h180 : CO g h h := Or.inr (Or.inr (Or.inl (show h = h by bk)))
  have h181 : NC A h X := «lemma:NChelper» g h X A h (by bk) (by bk) h180 (by bk)
  have h183 : RT h A X X A g := «proposition:13» g A h X (by bk) (by bk)
  have h184 : RT X A g h A X := «lemma:RTsymmetric» h A X X A g h183
  have h185 : RT D F E h A X := «lemma:RTcongruence» X A g h A X D F E h184 (by bk)
  obtain ⟨r, h187⟩ := «lemma:extension» E D E D (by bk) (by bk)
  have h190 : TR F E D := (show NC F E D by bk)
  have h191 : AS D F E F E D F D r := «proposition:32» F E D r h190 (by bk)
  have h192 : AO F E D h A X := «lemma:fivehelper» D F E F E D F D r h A X h191 h185
  have h195 : AO D E F h A X := «lemma:angleorderrespectscongruence2» F E D h A X D E F h192 (by bk)
  have h196 : AO h A Y h A X := «lemma:angleorderrespectscongruence2» D E F h A X h A Y h195 h95
  have h197 : SS Y X h g := «lemma:samesideflip» Y X g h h89
  have h199 : SS Y X h A := «lemma:samesidecollinear» Y X h g A h197 (by bk) (by bk)
  have h200 : SS Y X A h := «lemma:samesideflip» Y X h A h199
  have h202 : RA A h h := «lemma:ray4» A h h (Or.inr (Or.inl (show h = h by bk))) (by bk)
  have h206 : RA A X X := «lemma:ray4» A X X (Or.inr (Or.inl (show X = X by bk))) (by bk)
  obtain ⟨v, h207⟩ := «lemma:crossbar2» h A Y X h X h196 h200 h202 h206
  have h211 : SS h h A X := «lemma:samesidereflexive» A X h (by bk)
  have h212 : CO A X X := Or.inr (Or.inr (Or.inl (show X = X by bk)))
  have h215 : RA X h v := «lemma:ray4» X v h (Or.inl (show BE X v h by bk)) (by bk)
  have h216 : SS h v A X := «lemma:sameside2» h h A X X v h211 h212 h215
  obtain ⟨H, B, C, h217⟩ := id h216
  have h219 : SS v v A X := «lemma:samesidereflexive» A X v (by bk)
  have h221 : CO A A X := Or.inl (show A = A by bk)
  have h222 : RA A v Y := «lemma:ray5» A Y v (by bk)
  have h223 : SS v Y A X := «lemma:sameside2» v v A X A Y h219 h221 h222
  have h226 : SS Y h A X := «lemma:samesidetransitive» Y v A X h (by bk) (by bk)
  have h227 : CO A X A := Or.inr (Or.inl (show A = A by bk))
  have h228 : OS h A X g := ⟨A, (show BE h A g by bk), h227, (show NC A X h by bk)⟩
  have h229 : OS Y A X g := «lemma:planeseparation» Y h A X g h226 h228
  obtain ⟨n, h230⟩ := «proposition:10» A X (by bk)
  have h232 : IC n J := «proposition:III.02» J G P Q A X n h1 h2 (by bk) (by bk)
  have h233 : CO A n X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A n X by bk)))))
  have h236 : NC A n h := «lemma:NChelper» A X h A n (by bk) h227 (by bk) (by bk)
  obtain ⟨j, W, h239⟩ := «postulate:line-circle» J G P Q n h h1 h232 (by bk)
  have h242 : OS h A X W := ⟨n, (show BE h n W by bk), (show CO A X n by bk), (show NC A X h by bk)⟩
  have h243 : OS W A X h := «lemma:oppositesidesymmetric» h A X W h242
  have h245 : EA g A X A Y X := («proposition:III.32» J G P Q h g A X Y W h1 h21 (by bk) (by bk) (by bk) (by bk) h229 (by bk) h243).1
  have h247 : EA A Y X D F E := «lemma:equalanglestransitive» A Y X g A X D F E (by bk) h102
  have h249 : NC A X Y := «lemma:equalanglesNC» D E F A X Y (by bk)
  have h251 : TR X Y A := (show NC X Y A by bk)
  obtain ⟨d, h252⟩ := «lemma:extension» Y A Y A (by bk) (by bk)
  have h254 : AS A X Y X Y A X A d := «proposition:32» X Y A d h251 (by bk)
  have h256 : EA X Y A D F E := «lemma:equalanglestransitive» X Y A A Y X D F E (by bk) h247
  have h257 : EA X Y A E F D := «lemma:equalanglestransitive» X Y A D F E E F D h256 (by bk)
  have h259 : EA E D q X A d := «lemma:angleaddition» D E F E F D E D q A X Y X Y A X A d h119 (by bk) (by bk) h254
  have h260 : CO F D q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F D q by bk)))))
  have h262 : CO F D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h266 : NC q D E := «lemma:NChelper» F D E q D (by bk) h260 h262 (by bk)
  have h269 : CO Y A d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE Y A d by bk)))))
  have h270 : CO Y A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h274 : NC d A X := «lemma:NChelper» Y A X d A (by bk) h269 h270 (by bk)
  have h277 : EA q D E X A d := «lemma:equalanglestransitive» q D E E D q X A d (by bk) h259
  have h278 : EA q D E d A X := «lemma:equalanglestransitive» q D E X A d d A X h277 (by bk)
  have h282 : RA D E E := «lemma:ray4» D E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
  have h284 : SU q D E E F := ⟨h282, (show BE q D F by bk)⟩
  have h288 : RA A X X := «lemma:ray4» A X X (Or.inr (Or.inl (show X = X by bk))) (by bk)
  have h290 : SU d A X X Y := ⟨h288, (show BE d A Y by bk)⟩
  have h291 : EA E D F X A Y := «lemma:supplements» q D E d A X E F X Y h278 h284 h290
  exact ⟨X, Y, (show (ON X J) ∧ (ON Y J) ∧ (EA A X Y D E F) ∧ (EA A Y X D F E) ∧ (EA X A Y E D F) by bk)⟩

end Euclid
