import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_betweennesspreserved
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_doublereverse
import EuclidAuto.L_extension
import EuclidAuto.L_extensionunique
import EuclidAuto.L_pointreflectionisometry
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_rightreverse
import EuclidAuto.Prop10
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:linereflectionisometry» (B A C D E F : 𝕄) (h1 : RR B A C) (h2 : RR A B D) (h3 : BE C A E) (h4 : BE D B F) (h5 : EE A C A E) (h6 : EE B D B F) :
    EE C D E F := by
  obtain ⟨H, h7⟩ := id h1
  obtain ⟨G, h8⟩ := id h2
  obtain ⟨M, h11⟩ := «proposition:10» A B (by bk)
  have h14 : RR D B A := «lemma:8.2» A B D h2
  have h17 : RA B A M := «lemma:ray4» B M A (Or.inl (show BE B M A by bk)) (by bk)
  have h18 : RR D B M := «lemma:8.3» D B A M h14 h17
  have h19 : NC D B M := «lemma:rightangleNC» D B M h18
  have h22 : NE D M := by
    intro h20
    have h21 : CO D B M := Or.inr (Or.inl h20)
    exact nc_co_false h19 h21
  obtain ⟨R, h24⟩ := «lemma:extension» D M M D h22 (by bk)
  have h29 : CO D B F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D B F by bk)))))
  have h32 : RR D B A := «lemma:8.2» A B D h2
  have h33 : RR F B A := «lemma:collinearright» D B A F h32 h29 (by bk)
  have h34 : RR F B M := «lemma:8.3» F B A M h33 h17
  have h35 : NC F B M := «lemma:rightangleNC» F B M h34
  have h38 : NE F M := by
    intro h36
    have h37 : CO F B M := Or.inr (Or.inl h36)
    exact nc_co_false h35 h37
  obtain ⟨Q, h40⟩ := «lemma:extension» F M M F h38 (by bk)
  have h45 : MI D M R := ⟨(show BE D M R by bk), (show EE D M M R by bk)⟩
  have h48 : MI F M Q := ⟨(show BE F M Q by bk), (show EE F M M Q by bk)⟩
  have h52 : MI B M A := ⟨(show BE B M A by bk), (show EE B M M A by bk)⟩
  have h53 : EE F B Q A := «lemma:pointreflectionisometry» F M Q B A h48 h52 (by bk)
  have h55 : EE B F F B := «cn:equalityreverse» B F
  have h56 : EE B D F B := «lemma:congruencetransitive» B D B F F B (by bk) h55
  have h58 : RR C A B := «lemma:8.2» B A C (by bk)
  have h59 : RA A B M := «lemma:ray4» A M B (Or.inl (show BE A M B by bk)) (by bk)
  have h60 : RR C A M := «lemma:8.3» C A B M h58 h59
  have h66 : EE D M F M := «lemma:rightreverse» D B M F (by bk) (by bk) (by bk)
  have h71 : EE Q M D M := «lemma:congruencetransitive» Q M F M D M (by bk) (by bk)
  have h72 : EE Q M M R := «lemma:congruencetransitive» Q M D M M R h71 (by bk)
  have h78 : EE C M E M := «lemma:rightreverse» C A M E (by bk) (by bk) (by bk)
  have h81 : MI D M R := ⟨(show BE D M R by bk), (show EE D M M R by bk)⟩
  have h82 : MI F M Q := ⟨(show BE F M Q by bk), (show EE F M M Q by bk)⟩
  have h85 : MI B M A := ⟨(show BE B M A by bk), (show EE B M M A by bk)⟩
  have h86 : EE F B Q A := «lemma:pointreflectionisometry» F M Q B A h82 h85 (by bk)
  have h88 : NC D B A := «lemma:rightangleNC» D B A (by bk)
  have h90 : EE D B R A := «lemma:pointreflectionisometry» D M R B A h81 h85 (by bk)
  have h95 : EE Q A D B := «lemma:congruencetransitive» Q A F B D B (by bk) (by bk)
  have h96 : EE Q A R A := «lemma:congruencetransitive» Q A D B R A h95 h90
  have h101 : EE D F R Q := «lemma:pointreflectionisometry» D M R F Q (by bk) (by bk) (by bk)
  have h106 : BE Q A R := «lemma:betweennesspreserved» F B Q A D R (by bk) (by bk) (by bk) (by bk)
  have h107 : MI Q A R := ⟨h106, (show EE Q A A R by bk)⟩
  have h108 : EE E A A C := («lemma:doublereverse» C A A E (by bk)).1
  have h110 : MI E A C := ⟨(show BE E A C by bk), h108⟩
  have h165 : EE C D E F := by
    have hor : (NE E Q) ∨ (E = Q) := Classical.byCases (fun h : NE E Q => Or.inl h) (fun h => Or.inr (Classical.byContradiction h))
    rcases hor with h112 | h121
    · have h113 : EE E Q C R := «lemma:pointreflectionisometry» E A C Q R h110 h107 h112
      have h118 : EE E F C D := «axiom:5-line» M F M D Q E R C (by bk) (by bk) (by bk) (by bk) (by bk) (by bk)
      exact (show EE C D E F by bk)
    · have h122 : MI F M E := by subst h121; exact h48
      have h129 : EE F B E A := «lemma:pointreflectionisometry» F M E B A h122 (by bk) (by bk)
      have h130 : EE B D A R := «lemma:pointreflectionisometry» B M A D R (by bk) (by bk) (by bk)
      have h131 : EE F D E R := «lemma:pointreflectionisometry» F M E D R h122 (by bk) (by bk)
      have h132 : BE E A R := «lemma:betweennesspreserved» F B E A D R h129 h131 h130 (by bk)
      have h137 : EE A R B F := «lemma:congruencetransitive» A R B D B F (by bk) (by bk)
      have h139 : EE A R A E := «lemma:congruencetransitive» A R B F A E h137 (by bk)
      have h141 : EE A R A C := «lemma:congruencetransitive» A R A E A C h139 (by bk)
      have h142 : R = C := «lemma:extensionunique» E A R C h132 (by bk) h141
      have h143 : CO D B F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D B F by bk)))))
      have h147 : RR F B M := «lemma:collinearright» D B M F (by bk) h143 (by bk)
      have h149 : EE F M D M := «lemma:rightreverse» F B M D h147 (by bk) (by bk)
      have h152 : EE F M M R := «lemma:congruencetransitive» F M M D M R (by bk) (by bk)
      have h153 : EE F M M C := by subst h142; exact h152
      have h155 : EE F M M E := by have hr := (show EE F M M Q by bk); subst h121; exact hr
      have h156 : EE D M M E := «lemma:congruencetransitive» D M F M M E (by bk) h155
      have h160 : BE C M D := by have hr := (show BE R M D by bk); subst h142; exact hr
      have h161 : BE F M E := by have hr := (show BE F M Q by bk); subst h121; exact hr
      have h162 : EE C D F E := «cn:sumofparts» C M F M D E (by bk) (by bk) h160 h161
      exact (show EE C D E F by bk)
  exact h165

end Euclid
