import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleaddition2
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_anglesubtraction
import EuclidAuto.L_anglesumrespectscongruence
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_crossbar2
import EuclidAuto.L_doublesum
import EuclidAuto.L_doublesum2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_erectedperpendicularunique3
import EuclidAuto.L_legsmallerhypotenuse
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_samesidetransitive
import EuclidAuto.L_sumofequalsisdouble
import EuclidAuto.L_trichotomy2
import EuclidAuto.Prop04
import EuclidAuto.Prop05
import EuclidAuto.Prop08
import EuclidAuto.Prop10
import EuclidAuto.PropIV_5
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:IV.13A» (A B C D E : 𝕄) (h1 : EE A B B C) (h2 : EE B C C D) (h3 : EE C D D E) (h4 : EE D E E A) (h5 : EA E A B A B C) (h6 : EA A B C B C D) (h7 : EA B C D C D E) (h8 : EA C D E D E A) (h9 : SS A D B C) (h10 : SS E B D C) :
    ∃ X, (NE X B) ∧ (EE X B X A) ∧ (EE X B X C) ∧ (EE X B X D) ∧ (EE X B X E) := by
  have h11 : NC B C D := «lemma:equalanglesNC» A B C B C D h6
  have h13 : NC A B C := «lemma:equalanglesNC» B C D A B C (by bk)
  have h14 : NC C D E := «lemma:equalanglesNC» B C D C D E h7
  obtain ⟨F, J, h15⟩ := «proposition:IV.5» B C D h11
  have h21 : NE F C := «lemma:centernotoncircle» J F F B C (by bk) (by bk)
  have h22 : NE F D := «lemma:centernotoncircle» J F F B D (by bk) (by bk)
  have h24 : EE F C F D := «lemma:congruencetransitive» F C F B F D (by bk) (by bk)
  obtain ⟨m, h27⟩ := «proposition:10» B D (by bk)
  have h34 : CO B D B := Or.inr (Or.inl (show B = B by bk))
  have h35 : CO B m D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B m D by bk)))))
  have h38 : NC B m C := «lemma:NChelper» B D C B m (by bk) h34 (by bk) (by bk)
  have h41 : RR B m C := ⟨D, (show BE B m D by bk), (show EE B m D m by bk), (show EE B C D C by bk), (show NE m C by bk)⟩
  have h53 : CO C m F := by
    have hf : (¬(CO C m F)) → False := by
      intro h43
      have h47 : ¬(m = F) := by
        intro h44
        have h45 : CO C m F := Or.inr (Or.inr (Or.inl h44))
        exact (show ¬(CO C m F) by bk) h45
      have h48 : NE m F := h47
      have h49 : RR B m F := ⟨D, (show BE B m D by bk), (show EE B m D m by bk), (show EE B F D F by bk), h48⟩
      have h50 : CO m C F := «lemma:erectedperpendicularunique3» B m C F h41 h49
      exact (show ¬(CO C m F) by bk) (show CO C m F by bk)
    exact Classical.byContradiction hf
  have h54 : (C = m) ∨ (C = F) ∨ (m = F) ∨ (BE m C F) ∨ (BE C m F) ∨ (BE C F m) := h53
  have h97 : RA C m F := by
    rcases h54 with h57 | h63 | h69 | h74 | h89 | h93
    · have h61 : RA C m F := by
        have hf : (¬(RA C m F)) → False := by
          intro h58
          exact (show NE C m by bk) h57
        exact Classical.byContradiction hf
      exact h61
    · have h67 : RA C m F := by
        have hf : (¬(RA C m F)) → False := by
          intro h64
          exact (show NE C F by bk) h63
        exact Classical.byContradiction hf
      exact h67
    · have h72 : RA C m F := «lemma:ray4» C F m (Or.inr (Or.inl (show F = m by bk))) (by bk)
      exact h72
    · have h87 : RA C m F := by
        have hf : (¬(RA C m F)) → False := by
          intro h75
          have h78 : RR B m F := ⟨D, (show BE B m D by bk), (show EE B m D m by bk), (show EE B F D F by bk), (show NE m F by bk)⟩
          have h79 : RR F m B := «lemma:8.2» B m F h78
          have h80 : (LT F m F B) ∧ (LT m B F B) := «lemma:legsmallerhypotenuse» F m B h79
          have h83 : LT F C F m := ⟨C, (show BE F C m by bk), (show EE F C F C by bk)⟩
          have h84 : LT F C F B := «lemma:lessthantransitive» F C F m F B h83 (by bk)
          have h85 : LT F C F C := «lemma:lessthancongruence» F C F B F C h84 (by bk)
          have h86 : ¬(LT F C F C) := «lemma:trichotomy2» F C F C h85
          exact h86 h85
        exact Classical.byContradiction hf
      exact h87
    · have h91 : RA C m F := «lemma:ray4» C F m (Or.inr (Or.inr (h89))) (by bk)
      exact h91
    · have h95 : RA C m F := «lemma:ray4» C F m (Or.inl h93) (by bk)
      exact h95
  have h100 : CO C m C := Or.inr (Or.inl (show C = C by bk))
  have h101 : CO C m F := «lemma:rayimpliescollinear» C m F h97
  have h102 : NC C F B := «lemma:NChelper» C m B C F (by bk) h100 h101 (by bk)
  have h104 : TR C B F := (show NC C B F by bk)
  have h106 : CO B D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h109 : NC D m C := «lemma:NChelper» B D C D m (by bk) h106 (by bk) (by bk)
  have h111 : NC C F D := «lemma:NChelper» C m D C F (by bk) h100 h101 (by bk)
  have h113 : TR C D F := (show NC C D F by bk)
  have h116 : (EA B C F D C F) ∧ (EA F B C F D C) ∧ (EA C F B C F D) := «proposition:08» C B F C D F h104 h113 (by bk) (by bk) (by bk)
  have h123 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h124 : RA C F m := «lemma:ray5» C m F h97
  have h125 : EA B C F B C m := «lemma:equalangleshelper» B C F B C F B m (by bk) h123 h124
  have h130 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h131 : EA F C D m C D := «lemma:equalangleshelper» F C D F C D m D (by bk) h124 h130
  have h132 : AS B C F F C D B C D := ⟨m, h125, h131, (show BE B m D by bk)⟩
  have h135 : EA B C F F C D := «lemma:equalanglestransitive» B C F D C F F C D (by bk) (by bk)
  have h136 : DA B C D B C F := «lemma:sumofequalsisdouble» B C F F C D B C D h135 h132
  have h138 : TR F B C := (show NC F B C by bk)
  have h140 : IS F B C := ⟨h138, (show EE F B F C by bk)⟩
  have h141 : EA F B C F C B := «proposition:05» F B C h140
  have h144 : EA B C F F B C := «lemma:equalanglestransitive» B C F F C B F B C (by bk) (by bk)
  have h145 : AS B C F B C F B C D := «lemma:doublesum2» B C D B C F h136
  have h146 : AS F B C F B C B C D := «lemma:anglesumrespectscongruence» B C F B C F B C D F B C F B C h145 h144 h144
  have h147 : AS F B C F B C A B C := «lemma:angleaddition2» F B C F B C B C D A B C h146 (by bk)
  have h148 : DA A B C F B C := «lemma:doublesum» F B C A B C h147
  obtain ⟨p, h149⟩ := id h148
  have h158 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h160 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h161 : AO F B C A B C := ⟨A, p, C, (show BE A p C by bk), h158, h160, (show EA F B C A B p by bk)⟩
  have h164 : AO C B F A B C := «lemma:angleorderrespectscongruence2» F B C A B C C B F h161 (by bk)
  have h167 : AO C B F C B A := «lemma:angleorderrespectscongruence» C B F A B C C B A h164 (by bk)
  have h168 : SS D D B C := «lemma:samesidereflexive» B C D h11
  have h170 : RA B D m := «lemma:ray4» B m D (Or.inl (show BE B m D by bk)) (by bk)
  have h171 : CO B B C := Or.inl (show B = B by bk)
  have h172 : SS D m B C := «lemma:sameside2» D D B C B m h168 h171 h170
  have h173 : CO B C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h174 : SS D F B C := «lemma:sameside2» D m B C C F h172 h173 h97
  have h175 : SS A F B C := «lemma:samesidetransitive» A D B C F h9 h174
  obtain ⟨q, h177⟩ := «lemma:crossbar2» C B F A C A h167 (by bk) h160 h158
  have h181 : EA C B F C B q := «lemma:equalangleshelper» C B F C B F C q (by bk) h160 (by bk)
  have h183 : CO A C A := Or.inr (Or.inl (show A = A by bk))
  have h184 : CO A q C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A q C by bk)))))
  have h187 : NC A q B := «lemma:NChelper» A C B A q (by bk) h183 (by bk) (by bk)
  have h190 : CO B q B := Or.inr (Or.inl (show B = B by bk))
  have h191 : CO B F q := «lemma:rayimpliescollinear» B F q (by bk)
  have h194 : NC B F A := «lemma:NChelper» B q A B F (by bk) h190 (by bk) (by bk)
  have h197 : EA F B A q B A := «lemma:equalangleshelper» F B A F B A q A (by bk) (by bk) h158
  have h199 : AS C B F F B A C B A := ⟨q, h181, h197, (show BE C q A by bk)⟩
  have h201 : AS C B F C B F A B C := «lemma:anglesumrespectscongruence» F B C F B C A B C C B F C B F h147 (by bk) (by bk)
  have h203 : AS C B F C B F C B A := «lemma:angleaddition2» C B F C B F A B C C B A h201 (by bk)
  have h204 : EA F B A C B F := «lemma:anglesubtraction» C B F F B A C B A C B F h199 h203
  have h205 : EA F B A F B C := «lemma:equalanglestransitive» F B A C B F F B C h204 (by bk)
  have h208 : (EE F A F C) ∧ (EA B F A B F C) ∧ (EA B A F B C F) := «proposition:04» B F B F A C (by bk) (by bk) h205
  have h211 : TR F D C := (show NC F D C by bk)
  have h213 : IS F D C := ⟨h211, (show EE F D F C by bk)⟩
  have h214 : EA F D C F C D := «proposition:05» F D C h213
  have h216 : EA B C F F D C := «lemma:equalanglestransitive» B C F F C D F D C h135 (by bk)
  have h218 : EA B C D E D C := «lemma:equalanglestransitive» B C D C D E E D C h7 (by bk)
  have h220 : AS B C F B C F B C D := «lemma:doublesum2» B C D B C F h136
  have h221 : AS F D C F D C B C D := «lemma:anglesumrespectscongruence» B C F B C F B C D F D C F D C h220 h216 h216
  have h222 : AS F D C F D C E D C := «lemma:angleaddition2» F D C F D C B C D E D C h221 h218
  have h223 : DA E D C F D C := «lemma:doublesum» F D C E D C h222
  obtain ⟨r, h224⟩ := id h223
  have h233 : RA D E E := «lemma:ray4» D E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
  have h235 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h236 : AO F D C E D C := ⟨E, r, C, (show BE E r C by bk), h233, h235, (show EA F D C E D r by bk)⟩
  have h239 : AO C D F E D C := «lemma:angleorderrespectscongruence2» F D C E D C C D F h236 (by bk)
  have h242 : AO C D F C D E := «lemma:angleorderrespectscongruence» C D F E D C C D E h239 (by bk)
  have h244 : SS B B D C := «lemma:samesidereflexive» D C B (by bk)
  have h248 : RA D B m := «lemma:ray4» D m B (Or.inl (show BE D m B by bk)) (by bk)
  have h249 : CO D D C := Or.inl (show D = D by bk)
  have h250 : SS B m D C := «lemma:sameside2» B B D C D m h244 h249 h248
  have h251 : CO D C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h252 : SS B F D C := «lemma:sameside2» B m D C C F h250 h251 h97
  have h253 : SS E F D C := «lemma:samesidetransitive» E B D C F h10 h252
  obtain ⟨s, h255⟩ := «lemma:crossbar2» C D F E C E h242 (by bk) h235 h233
  have h259 : EA C D F C D s := «lemma:equalangleshelper» C D F C D F C s (by bk) h235 (by bk)
  have h261 : CO E C E := Or.inr (Or.inl (show E = E by bk))
  have h262 : CO E s C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E s C by bk)))))
  have h265 : NC E s D := «lemma:NChelper» E C D E s (by bk) h261 (by bk) (by bk)
  have h268 : CO D s D := Or.inr (Or.inl (show D = D by bk))
  have h269 : CO D F s := «lemma:rayimpliescollinear» D F s (by bk)
  have h272 : NC D F E := «lemma:NChelper» D s E D F (by bk) h268 (by bk) (by bk)
  have h275 : EA F D E s D E := «lemma:equalangleshelper» F D E F D E s E (by bk) (by bk) h233
  have h277 : AS C D F F D E C D E := ⟨s, h259, h275, (show BE C s E by bk)⟩
  have h279 : AS C D F C D F E D C := «lemma:anglesumrespectscongruence» F D C F D C E D C C D F C D F h222 (by bk) (by bk)
  have h281 : AS C D F C D F C D E := «lemma:angleaddition2» C D F C D F E D C C D E h279 (by bk)
  have h282 : EA F D E C D F := «lemma:anglesubtraction» C D F F D E C D E C D F h277 h281
  have h283 : EA F D E F D C := «lemma:equalanglestransitive» F D E C D F F D C h282 (by bk)
  have h287 : (EE F E F C) ∧ (EA D F E D F C) ∧ (EA D E F D C F) := «proposition:04» D F D F E C (by bk) (by bk) h283
  have h290 : EE F B F A := «lemma:congruencetransitive» F B F C F A (by bk) (by bk)
  have h292 : EE F B F E := «lemma:congruencetransitive» F B F C F E (by bk) (by bk)
  have h293 : NE F B := «axiom:nocollapse» F C F B h21 (by bk)
  exact ⟨F, (show (NE F B) ∧ (EE F B F A) ∧ (EE F B F C) ∧ (EE F B F D) ∧ (EE F B F E) by bk)⟩

end Euclid
