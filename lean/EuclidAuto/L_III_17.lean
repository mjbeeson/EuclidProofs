import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_centerunique
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_equaltorightisright
import EuclidAuto.L_extension
import EuclidAuto.L_insidecircle
import EuclidAuto.L_insidenoton
import EuclidAuto.L_layoff
import EuclidAuto.L_legsmallerhypotenuse
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_radiiequal
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_trichotomy2
import EuclidAuto.Prop04
import EuclidAuto.Prop11
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.17» (J E P Q A : 𝕄) (h1 : CI J E P Q) (h2 : OC A J) :
    ∃ X, TA A X J X := by
  obtain ⟨D, U, V, W, h3⟩ := id h2
  have h7 : E = U := «lemma:centerunique» J E P Q U V W h1 (by bk)
  have h8 : BE E D A := by have hr := (show BE U D A by bk); subst h7; exact hr
  have h9 : EE E D V W := by have hr := (show EE U D V W by bk); subst h7; exact hr
  have h10 : CI J E V W := by have hr := (show CI J U V W by bk); subst h7; exact hr
  have h12 : NE V W := «axiom:nocollapse» E D V W (by bk) h9
  have h13 : ON D J := ⟨V, W, E, h10, h9, h12⟩
  have h14 : EE E D P Q := «axiom:circle-center-radius» J E P Q D h1 h13
  have h15 : NE P Q := «axiom:nocollapse» E D P Q (by bk) h14
  obtain ⟨K, h17⟩ := «postulate:Euclid3» E A (by bk)
  have h19 : ON A K := ⟨E, A, E, h17, (show EE E A E A by bk), (show NE E A by bk)⟩
  have h21 : LT E D E A := ⟨D, h8, (show EE E D E D by bk)⟩
  have h23 : IC D K := ⟨E, E, A, h17, Or.inr (h21)⟩
  obtain ⟨G, h24⟩ := «proposition:11» E D A h8
  have h25 : NC E D G := «lemma:rightangleNC» E D G h24
  obtain ⟨H, F, h28⟩ := «postulate:line-circle» K E E A D G h17 h23 (by bk)
  have h31 : RR G D E := «lemma:8.2» E D G h24
  have h32 : CO G D F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G D F by bk)))))
  have h35 : RR F D E := «lemma:collinearright» G D E F h31 h32 (by bk)
  have h36 : RR E D F := «lemma:8.2» F D E h35
  have h37 : EE E A E F := «lemma:radiiequal» K E E A A F h17 h19 (by bk)
  have h38 : NC E D F := «lemma:rightangleNC» E D F h36
  obtain ⟨X, h40⟩ := «lemma:layoff» E F P Q (by bk) h15
  have h43 : ON X J := ⟨P, Q, E, h1, (show EE E X P Q by bk), h15⟩
  have h45 : EE E X E D := «lemma:congruencetransitive» E X P Q E D (by bk) (by bk)
  have h49 : RA E D A := «lemma:ray4» E A D (Or.inr (Or.inr (h8))) (by bk)
  have h50 : EA D E F A E X := «lemma:equalangleshelper» D E F D E F A X (by bk) h49 (by bk)
  have h53 : EA A E X F E D := «lemma:equalanglestransitive» A E X D E F F E D (by bk) (by bk)
  have h54 : EA E X A E D F := («proposition:04» E A E F X D h37 h45 h53).2.2
  have h55 : RR E X A := «lemma:equaltorightisright» E D F E X A h36 h54
  have h56 : NC E X A := «lemma:rightangleNC» E X A h55
  obtain ⟨Y, h59⟩ := «lemma:extension» A X A X (by bk) (by bk)
  have h62 : RR A X E := «lemma:8.2» E X A h55
  have h63 : CO A X Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A X Y by bk)))))
  have h112 : ¬(LC A Y J) := by
    intro h68
    obtain ⟨c, p, q, x, y, z, h69⟩ := id h68
    obtain ⟨u, v, w, h72⟩ := (show CA x y J z by bk)
    have h111 : ¬(LC A Y J) := by
      have hor : (x = X) ∨ (NE x X) := Classical.byCases (fun h : x = X => Or.inl h) (fun h => Or.inr h)
      rcases hor with h75 | h83
      · have h81 : ¬(LC A Y J) := by
          intro h76
          have h78 : IC X J := by have hr := (show IC x J by bk); subst h75; exact hr
          have h79 : ¬(ON X J) := «lemma:insidenoton» J E V W X h10 h78 h12
          exact h79 (show ON X J by bk)
        exact h81
      · have h85 : CO A X x := «lemma:collinear4» Y A X x (by bk) (by bk) (by bk)
        have h86 : RR x X E := «lemma:collinearright» A X E x h62 h85 h83
        have h87 : LT X E x E := («lemma:legsmallerhypotenuse» x X E h86).2
        have h88 : (x = E) ∨ (LT E x P Q) := «lemma:insidecircle» J E P Q x h1 h15 (by bk)
        have h109 : ¬(LC A Y J) := by
          rcases h88 with h90 | h97
          · have h95 : ¬(LC A Y J) := by
              intro h91
              have h92 : NC x X E := «lemma:rightangleNC» x X E h86
              exact (show NE x E by bk) (show x = E by bk)
            exact h95
          · have h107 : ¬(LC A Y J) := by
              intro h98
              have h99 : EE X E E X := «cn:equalityreverse» X E
              have h100 : LT E X x E := «lemma:lessthancongruence2» X E x E E X h87 h99
              have h101 : EE x E E x := «cn:equalityreverse» x E
              have h102 : LT E X E x := «lemma:lessthancongruence» E X x E E x h100 h101
              have h103 : LT E X P Q := «lemma:lessthantransitive» E X E x P Q h102 h97
              have h105 : LT E X E X := «lemma:lessthancongruence» E X P Q E X h103 (by bk)
              have h106 : ¬(LT E X E X) := «lemma:trichotomy2» E X E X h105
              exact h106 h105
            exact h107
        exact h109
    exact h111 h68
  have h113 : CO A X Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A X Y by bk)))))
  have h114 : TA A X J X := ⟨E, V, W, Y, h10, h43, (show BE A X Y by bk), h112, h113, (show NE A X by bk)⟩
  exact ⟨X, h114⟩

end Euclid
