import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_Euclid4
import EuclidAuto.L_III_02converse
import EuclidAuto.L_III_18
import EuclidAuto.L_III_31A
import EuclidAuto.L_III_32A
import EuclidAuto.L_NChelper
import EuclidAuto.L_anglesubtraction
import EuclidAuto.L_anglesumcongruence
import EuclidAuto.L_anglesumrespectscongruence
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_circleNC
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearright
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_radiiequal
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesideflip
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_samesidetransitive
import EuclidAuto.L_supplements2
import EuclidAuto.L_twosides
import EuclidAuto.Prop13
import EuclidAuto.Prop32
import EuclidAuto.PropIII_02
import EuclidAuto.PropIII_21
import EuclidAuto.PropIII_22
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.32» (J G P Q E F B D A C : 𝕄) (h1 : CI J G P Q) (h2 : TA E F J B) (h3 : BE E B F) (h4 : ON D J) (h5 : NE D B) (h6 : ON A J) (h7 : OS A B D F) (h8 : ON C J) (h9 : OS C B D E) :
    (EA F B D B A D) ∧ (EA E B D B C D) := by
  obtain ⟨c, p, q, x, h10⟩ := id h2
  have h14 : NE G B := «lemma:centernotoncircle» J G P Q B h1 (by bk)
  have h15 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 (by bk)
  have h16 : NE P Q := «axiom:nocollapse» G B P Q h14 h15
  have h20 : CO E F E := Or.inr (Or.inl (show E = E by bk))
  have h21 : CO E F F := Or.inr (Or.inr (Or.inl (show F = F by bk)))
  have h22 : CO E B F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h24 : PA G B E F B := «lemma:III.18» J G P Q E F B h1 h2
  obtain ⟨y, h25⟩ := id h24
  have h28 : NC y B G := «lemma:rightangleNC» y B G (by bk)
  have h29 : CO y B E := «lemma:collinear5» E F y B E (by bk) (by bk) (by bk) h20
  have h30 : CO y B F := «lemma:collinear5» E F y B F (by bk) (by bk) (by bk) h21
  have h31 : NC E F G := «lemma:NChelper» y B G E F h28 h29 h30 (by bk)
  have h36 : RR F B G := «lemma:collinearright» y B G F (by bk) h30 (by bk)
  have h37 : RR E B G := «lemma:collinearright» y B G E (by bk) h29 (by bk)
  have h40 : IC G J := ⟨G, P, Q, h1, Or.inl (show G = G by bk)⟩
  obtain ⟨I, H, h42⟩ := «postulate:line-circle» J G P Q G B h1 h40 (by bk)
  have h46 : RA B G H := «lemma:ray4» B H G (Or.inr (Or.inr ((show BE B G H by bk)))) (by bk)
  have h47 : RR F B H := «lemma:8.3» F B G H h36 h46
  have h48 : RR E B H := «lemma:8.3» E B G H h37 h46
  have h49 : SS G G E F := «lemma:samesidereflexive» E F G h31
  have h50 : SS G H E F := «lemma:sameside2» G G E F B H h49 h22 h46
  have h52 : SS D G E F := «lemma:III.32A» J G P Q E F B D h1 h2 h4 h5
  have h54 : SS H D E F := «lemma:samesidetransitive» H G E F D (by bk) (by bk)
  obtain ⟨t, r, s, h56⟩ := id h52
  have h58 : NC E B D := «lemma:NChelper» E F D E B (by bk) h20 (by bk) (by bk)
  have h61 : CO B D B := Or.inr (Or.inl (show B = B by bk))
  have h62 : OS E B D F := ⟨B, h3, h61, (show NC B D E by bk)⟩
  have h63 : OS F B D E := «lemma:oppositesidesymmetric» E B D F h62
  obtain ⟨o, h64⟩ := id h63
  obtain ⟨v, h66⟩ := id h7
  obtain ⟨u, h73⟩ := id h9
  have h331 : (EA F B D B A D) ∧ (EA E B D B C D) := by
    have hor : (D = H) ∨ (NE D H) := Classical.byCases (fun h : D = H => Or.inl h) (fun h => Or.inr h)
    rcases hor with h83 | h94
    · have h85 : BE B G D := by have hr := (show BE B G H by bk); subst h83; exact hr
      have h86 : RR F B D := by subst h83; exact h47
      have h87 : RR E B D := by subst h83; exact h48
      have h88 : RR B A D := «lemma:III.31A» J G P Q A B D h1 h6 (by bk) h4 h85 (by bk) (by bk)
      have h89 : RR B C D := «lemma:III.31A» J G P Q C B D h1 h8 (by bk) h4 h85 (by bk) (by bk)
      have h90 : EA F B D B A D := «lemma:Euclid4» F B D B A D h86 h88
      have h91 : EA E B D B C D := «lemma:Euclid4» E B D B C D h87 h89
      exact (show (EA F B D B A D) ∧ (EA E B D B C D) by bk)
    · have h95 : EE G B G D := «lemma:radiiequal» J G P Q B D h1 (by bk) h4
      have h96 : EE G B G H := «lemma:radiiequal» J G P Q B H h1 (by bk) (by bk)
      have h98 : NC B D H := «lemma:circleNC» G B D H h95 h96 (by bk) (by bk) (by bk) h94
      obtain ⟨d, a, b, h99⟩ := (show SS H G E F by bk)
      have h109 : SS D H F E := «lemma:samesideflip» D H E F (by bk)
      have h111 : (SS H F B D) ∨ (OS H B D F) := «lemma:twosides» B D H F (by bk) (by bk) h98 (by bk)
      have h329 : (EA F B D B A D) ∧ (EA E B D B C D) := by
        rcases h111 with h220 | h113
        · have h221 : OS H B D E := «lemma:planeseparation» H F B D E h220 h63
          obtain ⟨m, h222⟩ := id h221
          have h226 : SS H C B D := ⟨E, m, u, (show CO B D m by bk), (show CO B D u by bk), (show BE H m E by bk), (show BE C u E by bk), (show NC B D H by bk), (show NC B D C by bk)⟩
          have h227 : RR B D H := «lemma:III.31A» J G P Q D B H h1 h4 (by bk) (by bk) (by bk) h5 h94
          obtain ⟨w, h230⟩ := «lemma:extension» H D H D (by bk) (by bk)
          have h233 : TR B H D := (show NC B H D by bk)
          have h234 : AS D B H B H D B D w := «proposition:32» B H D w h233 (by bk)
          have h235 : RR H D B := «lemma:8.2» B D H h227
          have h236 : CO H D w := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H D w by bk)))))
          have h239 : RR w D B := «lemma:collinearright» H D B w h235 h236 (by bk)
          have h240 : RR B D w := «lemma:8.2» w D B h239
          have h243 : RA E H m := «lemma:ray4» E m H (Or.inl (show BE E m H by bk)) (by bk)
          have h244 : SS D m F E := «lemma:sameside2» D H F E E m h109 (by bk) h243
          obtain ⟨j, h, i, h246⟩ := (show SS m D F E by bk)
          have h248 : (B = D) ∨ (B = m) ∨ (D = m) ∨ (BE D B m) ∨ (BE B D m) ∨ (BE B m D) := (show CO B D m by bk)
          have h284 : RA B D m := by
            rcases h248 with h250 | h255 | h261 | h266 | h276 | h280
            · have h253 : RA B D m := by
                have hf : (¬(RA B D m)) → False := by
                  intro h251
                  exact (show NE B D by bk) h250
                exact Classical.byContradiction hf
              exact h253
            · have h259 : RA B D m := by
                have hf : (¬(RA B D m)) → False := by
                  intro h256
                  have h257 : CO F E m := by have hr := (show CO F E B by bk); subst h255; exact hr
                  exact nc_co_false (show NC F E m by bk) h257
                exact Classical.byContradiction hf
              exact h259
            · have h264 : RA B D m := «lemma:ray4» B m D (Or.inr (Or.inl (show m = D by bk))) (by bk)
              exact h264
            · have h274 : RA B D m := by
                have hf : (¬(RA B D m)) → False := by
                  intro h267
                  have h268 : OS D F E m := ⟨B, h266, (show CO F E B by bk), (show NC F E D by bk)⟩
                  have h269 : OS m F E m := «lemma:planeseparation» m D F E m (by bk) h268
                  obtain ⟨k, h270⟩ := id h269
                  exact (show NE m m by bk) (show m = m by bk)
                exact Classical.byContradiction hf
              exact h274
            · have h278 : RA B D m := «lemma:ray4» B m D (Or.inr (Or.inr (h276))) (by bk)
              exact h278
            · have h282 : RA B D m := «lemma:ray4» B m D (Or.inl h280) (by bk)
              exact h282
          have h290 : RA B H H := «lemma:ray4» B H H (Or.inr (Or.inl (show H = H by bk))) (by bk)
          have h291 : EA H B D H B m := «lemma:equalangleshelper» H B D H B D H m (by bk) h290 h284
          have h296 : RA B E E := «lemma:ray4» B E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
          have h297 : EA D B E m B E := «lemma:equalangleshelper» D B E D B E m E (by bk) h284 h296
          have h298 : AS H B D D B E H B E := ⟨m, h291, h297, (show BE H m E by bk)⟩
          have h303 : AS H B D B H D B D w := «lemma:anglesumrespectscongruence» D B H B H D B D w H B D B H D h234 (by bk) (by bk)
          have h304 : RR H B E := «lemma:8.2» E B H h48
          have h305 : EA B D w H B E := «lemma:Euclid4» B D w H B E h240 h304
          have h306 : AS H B D B H D H B E := «lemma:anglesumcongruence» H B D B H D B D w H B E h303 h305
          have h307 : EA D B E B H D := «lemma:anglesubtraction» H B D D B E H B E B H D h298 h306
          have h308 : EA B H D B C D := «proposition:III.21» J G P Q H B D C h1 (by bk) (by bk) h4 h8 h226
          have h309 : EA D B E B C D := «lemma:equalanglestransitive» D B E B H D B C D h307 h308
          have h311 : EA E B D B C D := «lemma:equalanglestransitive» E B D D B E B C D (by bk) h309
          have h312 : SS C F B D := ⟨E, u, B, (show CO B D u by bk), h61, (show BE C u E by bk), (show BE F B E by bk), (show NC B D C by bk), (show NC B D F by bk)⟩
          have h313 : OS F B D A := «lemma:oppositesidesymmetric» A B D F h7
          have h314 : OS C B D A := «lemma:planeseparation» C F B D A h312 h313
          obtain ⟨n, h315⟩ := id h314
          have h318 : IC n J := «proposition:III.02» J G P Q C A n h1 h8 h6 (by bk)
          have h319 : BE B n D := «lemma:III.02converse» J G P Q B D n h1 h16 (by bk) h4 (by bk) (by bk) h318
          have h320 : CR B D C A := ⟨n, h319, (show BE C n A by bk)⟩
          have h321 : RT B C D B A D := «proposition:III.22» J G P Q B C D A h1 (by bk) h8 h4 h6 h320 (by bk) (by bk)
          have h322 : RT E B D D B F := «proposition:13» F B E D (by bk) (by bk)
          have h323 : EA D B F B A D := («lemma:supplements2» E B D D B F B C D B A D h322 h311 h321).1
          have h325 : EA F B D B A D := «lemma:equalanglestransitive» F B D D B F B A D (by bk) h323
          exact (show (EA F B D B A D) ∧ (EA E B D B C D) by bk)
        · obtain ⟨m, h114⟩ := id h113
          have h118 : SS H A B D := ⟨F, m, v, (show CO B D m by bk), (show CO B D v by bk), (show BE H m F by bk), (show BE A v F by bk), (show NC B D H by bk), (show NC B D A by bk)⟩
          have h119 : RR B D H := «lemma:III.31A» J G P Q D B H h1 h4 (by bk) (by bk) (by bk) h5 h94
          obtain ⟨w, h122⟩ := «lemma:extension» H D H D (by bk) (by bk)
          have h125 : TR B H D := (show NC B H D by bk)
          have h126 : AS D B H B H D B D w := «proposition:32» B H D w h125 (by bk)
          have h127 : RR H D B := «lemma:8.2» B D H h119
          have h128 : CO H D w := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H D w by bk)))))
          have h131 : RR w D B := «lemma:collinearright» H D B w h127 h128 (by bk)
          have h132 : RR B D w := «lemma:8.2» w D B h131
          have h135 : RA F H m := «lemma:ray4» F m H (Or.inl (show BE F m H by bk)) (by bk)
          have h136 : SS D m E F := «lemma:sameside2» D H E F F m (by bk) h21 h135
          obtain ⟨j, h, i, h138⟩ := (show SS m D E F by bk)
          have h140 : (B = D) ∨ (B = m) ∨ (D = m) ∨ (BE D B m) ∨ (BE B D m) ∨ (BE B m D) := (show CO B D m by bk)
          have h176 : RA B D m := by
            rcases h140 with h142 | h147 | h153 | h158 | h168 | h172
            · have h145 : RA B D m := by
                have hf : (¬(RA B D m)) → False := by
                  intro h143
                  exact (show NE B D by bk) h142
                exact Classical.byContradiction hf
              exact h145
            · have h151 : RA B D m := by
                have hf : (¬(RA B D m)) → False := by
                  intro h148
                  have h149 : CO E F m := by have hr := (show CO E F B by bk); subst h147; exact hr
                  exact nc_co_false (show NC E F m by bk) h149
                exact Classical.byContradiction hf
              exact h151
            · have h156 : RA B D m := «lemma:ray4» B m D (Or.inr (Or.inl (show m = D by bk))) (by bk)
              exact h156
            · have h166 : RA B D m := by
                have hf : (¬(RA B D m)) → False := by
                  intro h159
                  have h160 : OS D E F m := ⟨B, h158, (show CO E F B by bk), (show NC E F D by bk)⟩
                  have h161 : OS m E F m := «lemma:planeseparation» m D E F m (by bk) h160
                  obtain ⟨k, h162⟩ := id h161
                  exact (show NE m m by bk) (show m = m by bk)
                exact Classical.byContradiction hf
              exact h166
            · have h170 : RA B D m := «lemma:ray4» B m D (Or.inr (Or.inr (h168))) (by bk)
              exact h170
            · have h174 : RA B D m := «lemma:ray4» B m D (Or.inl h172) (by bk)
              exact h174
          have h182 : RA B H H := «lemma:ray4» B H H (Or.inr (Or.inl (show H = H by bk))) (by bk)
          have h183 : EA H B D H B m := «lemma:equalangleshelper» H B D H B D H m (by bk) h182 h176
          have h188 : RA B F F := «lemma:ray4» B F F (Or.inr (Or.inl (show F = F by bk))) (by bk)
          have h189 : EA D B F m B F := «lemma:equalangleshelper» D B F D B F m F (by bk) h176 h188
          have h190 : AS H B D D B F H B F := ⟨m, h183, h189, (show BE H m F by bk)⟩
          have h195 : AS H B D B H D B D w := «lemma:anglesumrespectscongruence» D B H B H D B D w H B D B H D h126 (by bk) (by bk)
          have h196 : RR H B F := «lemma:8.2» F B H h47
          have h197 : EA B D w H B F := «lemma:Euclid4» B D w H B F h132 h196
          have h198 : AS H B D B H D H B F := «lemma:anglesumcongruence» H B D B H D B D w H B F h195 h197
          have h199 : EA D B F B H D := «lemma:anglesubtraction» H B D D B F H B F B H D h190 h198
          have h200 : EA B H D B A D := «proposition:III.21» J G P Q H B D A h1 (by bk) (by bk) h4 h6 h118
          have h201 : EA D B F B A D := «lemma:equalanglestransitive» D B F B H D B A D h199 h200
          have h203 : EA F B D B A D := «lemma:equalanglestransitive» F B D D B F B A D (by bk) h201
          have h204 : SS A E B D := ⟨F, v, B, (show CO B D v by bk), h61, (show BE A v F by bk), h3, (show NC B D A by bk), (show NC B D E by bk)⟩
          have h205 : OS E B D C := «lemma:oppositesidesymmetric» C B D E h9
          have h206 : OS A B D C := «lemma:planeseparation» A E B D C h204 h205
          obtain ⟨n, h207⟩ := id h206
          have h210 : IC n J := «proposition:III.02» J G P Q A C n h1 h6 h8 (by bk)
          have h211 : BE B n D := «lemma:III.02converse» J G P Q B D n h1 h16 (by bk) h4 (by bk) (by bk) h210
          have h212 : CR B D A C := ⟨n, h211, (show BE A n C by bk)⟩
          have h213 : RT B A D B C D := «proposition:III.22» J G P Q B A D C h1 (by bk) h6 h4 h8 h212 (by bk) (by bk)
          have h214 : RT F B D D B E := «proposition:13» E B F D h3 (by bk)
          have h215 : EA D B E B C D := («lemma:supplements2» F B D D B E B A D B C D h214 h203 h213).1
          have h217 : EA E B D B C D := «lemma:equalanglestransitive» E B D D B E B C D (by bk) h215
          exact (show (EA F B D B A D) ∧ (EA E B D B C D) by bk)
      exact h329
  exact h331

end Euclid
