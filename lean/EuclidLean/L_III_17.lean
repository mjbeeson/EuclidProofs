import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_centerunique
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_equaltorightisright
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_insidecircle
import EuclidLean.L_insidenoton
import EuclidLean.L_layoff
import EuclidLean.L_legsmallerhypotenuse
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_lessthantransitive
import EuclidLean.L_radiiequal
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.L_trichotomy2
import EuclidLean.Prop04
import EuclidLean.Prop11

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.17» (J E P Q A : 𝕄) (h1 : CI J E P Q) (h2 : OC A J) :
    ∃ X, TA A X J X := by
  obtain ⟨D, U, V, W, h3⟩ := id h2
  have h4 : CI J U V W := h3.1
  have h5 : BE U D A := h3.2.1
  have h6 : EE U D V W := h3.2.2
  have h7 : E = U := «lemma:centerunique» J E P Q U V W h1 h4
  have h8 : BE E D A := by subst h7; exact h5
  have h9 : EE E D V W := by subst h7; exact h6
  have h10 : CI J E V W := by subst h7; exact h4
  have h11 : NE E D := («lemma:betweennotequal» E D A h8).2.1
  have h12 : NE V W := «axiom:nocollapse» E D V W h11 h9
  have h13 : ON D J := ⟨V, W, E, h10, h9, h12⟩
  have h14 : EE E D P Q := «axiom:circle-center-radius» J E P Q D h1 h13
  have h15 : NE P Q := «axiom:nocollapse» E D P Q h11 h14
  have h16 : NE E A := («lemma:betweennotequal» E D A h8).2.2
  obtain ⟨K, h17⟩ := «postulate:Euclid3» E A h16
  have h18 : EE E A E A := «cn:congruencereflexive» E A
  have h19 : ON A K := ⟨E, A, E, h17, h18, h16⟩
  have h20 : EE E D E D := «cn:congruencereflexive» E D
  have h21 : LT E D E A := ⟨D, h8, h20⟩
  have h22 : (D = E) ∨ (LT E D E A) := Or.inr (h21)
  have h23 : IC D K := ⟨E, E, A, h17, Or.inr (h21)⟩
  obtain ⟨G, h24⟩ := «proposition:11» E D A h8
  have h25 : NC E D G := «lemma:rightangleNC» E D G h24
  have h26 : NE D G := («lemma:NCdistinct» E D G h25).2.1
  have h27 : NE G D := «lemma:inequalitysymmetric» D G h26
  obtain ⟨H, F, h28⟩ := «postulate:line-circle» K E E A D G h17 h23 h27
  have h29 : BE G D F := h28.2.1
  have h30 : ON F K := h28.2.2.2.1
  have h31 : RR G D E := «lemma:8.2» E D G h24
  have h32 : CO G D F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h29))))
  have h33 : NE D F := («lemma:betweennotequal» G D F h29).1
  have h34 : NE F D := «lemma:inequalitysymmetric» D F h33
  have h35 : RR F D E := «lemma:collinearright» G D E F h31 h32 h34
  have h36 : RR E D F := «lemma:8.2» F D E h35
  have h37 : EE E A E F := «lemma:radiiequal» K E E A A F h17 h19 h30
  have h38 : NC E D F := «lemma:rightangleNC» E D F h36
  have h39 : NE E F := («lemma:NCdistinct» E D F h38).2.2.1
  obtain ⟨X, h40⟩ := «lemma:layoff» E F P Q h39 h15
  have h41 : RA E F X := h40.1
  have h42 : EE E X P Q := h40.2
  have h43 : ON X J := ⟨P, Q, E, h1, h42, h15⟩
  have h44 : EE P Q E D := «lemma:congruencesymmetric» E D P Q h14
  have h45 : EE E X E D := «lemma:congruencetransitive» E X P Q E D h42 h44
  have h46 : NC D E F := («lemma:NCorder» E D F h38).1
  have h47 : EA D E F D E F := «lemma:equalanglesreflexive» D E F h46
  have h48 : (BE E A D) ∨ (A = D) ∨ (BE E D A) := Or.inr (Or.inr (h8))
  have h49 : RA E D A := «lemma:ray4» E A D (Or.inr (Or.inr (h8))) h11
  have h50 : EA D E F A E X := «lemma:equalangleshelper» D E F D E F A X h47 h49 h41
  have h51 : EA A E X D E F := «lemma:equalanglessymmetric» D E F A E X h50
  have h52 : EA D E F F E D := «lemma:ABCequalsCBA» D E F h46
  have h53 : EA A E X F E D := «lemma:equalanglestransitive» A E X D E F F E D h51 h52
  have h54 : EA E X A E D F := («proposition:04» E A E F X D h37 h45 h53).2.2
  have h55 : RR E X A := «lemma:equaltorightisright» E D F E X A h36 h54
  have h56 : NC E X A := «lemma:rightangleNC» E X A h55
  have h57 : NE X A := («lemma:NCdistinct» E X A h56).2.1
  have h58 : NE A X := «lemma:inequalitysymmetric» X A h57
  obtain ⟨Y, h59⟩ := «lemma:extension» A X A X h58 h58
  have h60 : BE A X Y := h59.1
  have h61 : EE X Y A X := h59.2
  have h62 : RR A X E := «lemma:8.2» E X A h55
  have h63 : CO A X Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h60))))
  have h64 : CO A Y X := («lemma:collinearorder» A X Y h63).2.2.2.1
  have h65 : CO Y A X := («lemma:collinearorder» A Y X h64).1
  have h66 : NE A Y := («lemma:betweennotequal» A X Y h60).2.2
  have h67 : NE Y A := «lemma:inequalitysymmetric» A Y h66
  have h112 : ¬(LC A Y J) := by
    intro h68
    obtain ⟨c, p, q, x, y, z, h69⟩ := id h68
    have h70 : CO A Y x := h69.2.1
    have h71 : CA x y J z := h69.2.2.2.2
    obtain ⟨u, v, w, h72⟩ := id h71
    have h73 : IC x J := h72.2.2.2.1
    have h111 : ¬(LC A Y J) := by
      have hor : (x = X) ∨ (NE x X) := Classical.byCases (fun h : x = X => Or.inl h) (fun h => Or.inr h)
      rcases hor with h75 | h83
      · have h81 : ¬(LC A Y J) := by
          intro h76
          have h77 : X = x := «lemma:equalitysymmetric» x X h75
          have h78 : IC X J := by subst h75; exact h73
          have h79 : ¬(ON X J) := «lemma:insidenoton» J E V W X h10 h78 h12
          have h80 : ON X J := h43
          exact h79 h80
        exact h81
      · have h84 : CO Y A x := («lemma:collinearorder» A Y x h70).1
        have h85 : CO A X x := «lemma:collinear4» Y A X x h65 h84 h67
        have h86 : RR x X E := «lemma:collinearright» A X E x h62 h85 h83
        have h87 : LT X E x E := («lemma:legsmallerhypotenuse» x X E h86).2
        have h88 : (x = E) ∨ (LT E x P Q) := «lemma:insidecircle» J E P Q x h1 h15 h73
        have h109 : ¬(LC A Y J) := by
          rcases h88 with h90 | h97
          · have h95 : ¬(LC A Y J) := by
              intro h91
              have h92 : NC x X E := «lemma:rightangleNC» x X E h86
              have h93 : NE x E := («lemma:NCdistinct» x X E h92).2.2.1
              have h94 : x = E := h90
              exact h93 h94
            exact h95
          · have h107 : ¬(LC A Y J) := by
              intro h98
              have h99 : EE X E E X := «cn:equalityreverse» X E
              have h100 : LT E X x E := «lemma:lessthancongruence2» X E x E E X h87 h99
              have h101 : EE x E E x := «cn:equalityreverse» x E
              have h102 : LT E X E x := «lemma:lessthancongruence» E X x E E x h100 h101
              have h103 : LT E X P Q := «lemma:lessthantransitive» E X E x P Q h102 h97
              have h104 : EE P Q E X := «lemma:congruencesymmetric» E X P Q h42
              have h105 : LT E X E X := «lemma:lessthancongruence» E X P Q E X h103 h104
              have h106 : ¬(LT E X E X) := «lemma:trichotomy2» E X E X h105
              exact h106 h105
            exact h107
        exact h109
    exact h111 h68
  have h113 : CO A X Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h60))))
  have h114 : TA A X J X := ⟨E, V, W, Y, h10, h43, h60, h112, h113, h58⟩
  exact ⟨X, h114⟩

end Euclid
