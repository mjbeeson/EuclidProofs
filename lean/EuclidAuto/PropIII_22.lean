import EuclidAuto.Basic
import EuclidAuto.L_RTcongruence
import EuclidAuto.L_RTsymmetric
import EuclidAuto.L_angleaddition
import EuclidAuto.L_anglesumcommutative
import EuclidAuto.L_anglesumrespectscongruence
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_circleNC
import EuclidAuto.L_collinear4
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_radiiequal
import EuclidAuto.L_ray4
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_samesidetransitive
import EuclidAuto.Prop13
import EuclidAuto.Prop32
import EuclidAuto.PropIII_21
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.22» (J F P Q A B C D : 𝕄) (h1 : CI J F P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : ON D J) (h6 : CR A C B D) (h7 : NE A B) (h8 : NE B C) :
    RT A B C A D C := by
  obtain ⟨M, h9⟩ := id h6
  have h21 : NE F A := «lemma:centernotoncircle» J F P Q A h1 h2
  have h22 : NE F B := «lemma:centernotoncircle» J F P Q B h1 h3
  have h23 : NE F C := «lemma:centernotoncircle» J F P Q C h1 h4
  have h26 : EE F A F B := «lemma:radiiequal» J F P Q A B h1 h2 h3
  have h27 : EE F A F C := «lemma:radiiequal» J F P Q A C h1 h2 h4
  have h28 : EE F A F D := «lemma:radiiequal» J F P Q A D h1 h2 h5
  have h29 : EE F C F B := «lemma:radiiequal» J F P Q C B h1 h4 h3
  have h30 : EE F C F A := «lemma:radiiequal» J F P Q C A h1 h4 h2
  have h31 : EE F C F D := «lemma:radiiequal» J F P Q C D h1 h4 h5
  have h32 : NC A B C := «lemma:circleNC» F A B C h26 h27 (by bk) h7 (by bk) h8
  have h33 : CO A M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A M C by bk)))))
  have h42 : NE C D := by
    intro h34
    have h35 : BE B M C := by have hr := (show BE B M D by bk); subst h34; exact hr
    have h36 : CO B M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h35))))
    have h39 : CO C B A := «lemma:collinear4» M C B A (by bk) (by bk) (by bk)
    exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
  have h51 : NE D A := by
    intro h43
    have h45 : BE B M A := by have hr := (show BE B M D by bk); subst h43; exact hr
    have h46 : CO B M A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h45))))
    have h49 : CO A B C := «lemma:collinear4» M A B C (by bk) (by bk) (by bk)
    exact nc_co_false (show NC A B C by bk) h49
  have h54 : NC C B D := «lemma:circleNC» F C B D h29 h31 (by bk) (by bk) h42 (by bk)
  have h55 : NC C B A := «lemma:circleNC» F C B A h29 h30 (by bk) (by bk) (by bk) (by bk)
  have h56 : NC A B D := «lemma:circleNC» F A B D h26 h28 (by bk) h7 (by bk) (by bk)
  have h58 : CO C B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h59 : SS D D C B := «lemma:samesidereflexive» C B D h54
  have h61 : RA B D M := «lemma:ray4» B M D (Or.inl (show BE B M D by bk)) (by bk)
  have h62 : SS D M C B := «lemma:sameside2» D D C B B M h59 h58 h61
  have h64 : CO C C B := Or.inl (show C = C by bk)
  have h65 : SS A A C B := «lemma:samesidereflexive» C B A h55
  have h68 : RA C A M := «lemma:ray4» C M A (Or.inl (show BE C M A by bk)) (by bk)
  have h69 : SS A M C B := «lemma:sameside2» A A C B C M h65 h64 h68
  have h71 : SS A D C B := «lemma:samesidetransitive» A M C B D h69 (by bk)
  have h73 : CO A A B := Or.inl (show A = A by bk)
  have h74 : SS C C A B := «lemma:samesidereflexive» A B C h32
  have h76 : RA A C M := «lemma:ray4» A M C (Or.inl (show BE A M C by bk)) (by bk)
  have h77 : SS C M A B := «lemma:sameside2» C C A B A M h74 h73 h76
  have h78 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h79 : SS D D A B := «lemma:samesidereflexive» A B D h56
  have h80 : SS D M A B := «lemma:sameside2» D D A B B M h79 h78 h61
  have h82 : SS C D A B := «lemma:samesidetransitive» C M A B D h77 (by bk)
  have h83 : EA C A B C D B := «proposition:III.21» J F P Q A C B D h1 h2 h4 h3 h5 h71
  have h84 : EA A C B A D B := «proposition:III.21» J F P Q C A B D h1 h4 h2 h3 h5 h82
  have h89 : RA D A A := «lemma:ray4» D A A (Or.inr (Or.inl (show A = A by bk))) h51
  have h92 : RA D B M := «lemma:ray4» D M B (Or.inl (show BE D M B by bk)) (by bk)
  have h93 : EA A D B A D M := «lemma:equalangleshelper» A D B A D B A M (by bk) h89 h92
  have h97 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h98 : EA B D C M D C := «lemma:equalangleshelper» B D C B D C M C (by bk) h92 h97
  have h99 : AS A D B B D C A D C := ⟨M, h93, h98, (show BE A M C by bk)⟩
  have h103 : EA B D C C A B := «lemma:equalanglestransitive» B D C C D B C A B (by bk) (by bk)
  have h104 : AS A C B C A B A D C := «lemma:anglesumrespectscongruence» A D B B D C A D C A C B C A B h99 (by bk) h103
  have h105 : AS C A B A C B A D C := («lemma:anglesumcommutative» A C B C A B A D C h104).2
  obtain ⟨G, h106⟩ := «lemma:extension» C B C B (by bk) (by bk)
  have h109 : TR A C B := (show NC A C B by bk)
  have h110 : AS B A C A C B A B G := «proposition:32» A C B G h109 (by bk)
  have h115 : EA A B G A D C := «lemma:angleaddition» B A C A C B A B G C A B A C B A D C h110 (by bk) (by bk) h105
  have h117 : RT C B A A B G := «proposition:13» G B C A (by bk) h32
  have h118 : RT A B G C B A := «lemma:RTsymmetric» C B A A B G h117
  have h119 : RT A D C C B A := «lemma:RTcongruence» A B G C B A A D C h118 h115
  have h120 : RT C B A A D C := «lemma:RTsymmetric» A D C C B A h119
  have h122 : RT A B C A D C := «lemma:RTcongruence» C B A A D C A B C h120 (by bk)
  exact h122

end Euclid
