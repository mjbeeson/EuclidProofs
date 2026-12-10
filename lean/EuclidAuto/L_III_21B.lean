import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_III_02converse
import EuclidAuto.L_III_21A
import EuclidAuto.L_angleaddition
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_circleNC
import EuclidAuto.L_collinear4
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_extension
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_radiiequal
import EuclidAuto.L_ray4
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_samesidetransitive
import EuclidAuto.L_twosides
import EuclidAuto.PropIII_02
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.21B» (J F P Q A B D E : 𝕄) (h1 : CI J F P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON D J) (h5 : ON E J) (h6 : SS A E B D) (h7 : ¬(SS F A B D)) :
    EA B A D B E D := by
  obtain ⟨x, u, v, h8⟩ := id h6
  have h19 : NE F A := «lemma:centernotoncircle» J F P Q A h1 h2
  have h21 : NE F B := «lemma:centernotoncircle» J F P Q B h1 h3
  have h23 : NE F D := «lemma:centernotoncircle» J F P Q D h1 h4
  have h25 : NE F E := «lemma:centernotoncircle» J F P Q E h1 h5
  have h27 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 h2
  have h28 : NE P Q := «axiom:nocollapse» F A P Q h19 h27
  obtain ⟨C, h29⟩ := «lemma:extension» A F P Q (by bk) h28
  have h32 : ON C J := ⟨P, Q, F, h1, (show EE F C P Q by bk), h28⟩
  have h62 : OS A B D C := by
    have hor : (CO B D F) ∨ (¬(CO B D F)) := Classical.byCases (fun h : CO B D F => Or.inl h) (fun h => Or.inr h)
    rcases hor with h38 | h41
    · have h39 : OS A B D C := ⟨F, (show BE A F C by bk), h38, (show NC B D A by bk)⟩
      exact h39
    · have h44 : NC B D F := by
        have hf : (CO B D F) → False := by
          intro h42
          exact (show ¬(CO B D F) by bk) h42
        exact nc_of_not_co hf
      have h45 : (SS F A B D) ∨ (OS F B D A) := «lemma:twosides» B D F A (by bk) h19 h44 (by bk)
      have h60 : OS A B D C := by
        rcases h45 with h47 | h52
        · have h50 : OS A B D C := by
            have hf : (¬(OS A B D C)) → False := by
              intro h48
              exact (show ¬(SS F A B D) by bk) h47
            exact Classical.byContradiction hf
          exact h50
        · have h53 : OS A B D F := «lemma:oppositesidesymmetric» F B D A h52
          obtain ⟨Z, h54⟩ := id h53
          have h57 : BE A Z C := «lemma:3.6b» A Z F C (by bk) (by bk)
          have h58 : OS A B D C := ⟨Z, h57, (show CO B D Z by bk), (show NC B D A by bk)⟩
          exact h58
      exact h60
  obtain ⟨H, h63⟩ := id h62
  have h66 : IC H J := «proposition:III.02» J F P Q A C H h1 h2 h32 (by bk)
  have h67 : BE B H D := «lemma:III.02converse» J F P Q B D H h1 h28 h3 h4 (by bk) (by bk) h66
  have h69 : OS E B D C := «lemma:planeseparation» E A B D C (by bk) h62
  obtain ⟨K, h70⟩ := id h69
  have h73 : IC K J := «proposition:III.02» J F P Q E C K h1 h5 h32 (by bk)
  have h74 : BE B K D := «lemma:III.02converse» J F P Q B D K h1 h28 h3 h4 (by bk) (by bk) h73
  have h92 : NE B C := by
    intro h80
    have h82 : BE A H B := by have hr := (show BE A H C by bk); subst h80; exact hr
    have h83 : CO A H B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h82))))
    have h85 : CO B H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h67))))
    have h86 : CO H A D := «lemma:collinear4» B H A D (by bk) h85 (by bk)
    have h89 : CO A D B := «lemma:collinear4» H A D B h86 (by bk) (by bk)
    exact nc_co_false (show NC A B D by bk) (show CO A B D by bk)
  have h106 : NE D C := by
    intro h93
    have h95 : BE A H D := by have hr := (show BE A H C by bk); subst h93; exact hr
    have h96 : CO A H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h95))))
    have h99 : CO D H B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D H B by bk)))))
    have h101 : CO H A B := «lemma:collinear4» D H A B (by bk) h99 (by bk)
    have h104 : CO A B D := «lemma:collinear4» H A B D h101 (by bk) (by bk)
    exact nc_co_false (show NC A B D by bk) h104
  have h109 : EE F A F B := «lemma:radiiequal» J F P Q A B h1 h2 h3
  have h110 : EE F A F C := «lemma:radiiequal» J F P Q A C h1 h2 h32
  have h111 : EE F A F D := «lemma:radiiequal» J F P Q A D h1 h2 h4
  have h112 : EE F B F C := «lemma:radiiequal» J F P Q B C h1 h3 h32
  have h113 : EE F B F D := «lemma:radiiequal» J F P Q B D h1 h3 h4
  have h114 : EE F C F D := «lemma:radiiequal» J F P Q C D h1 h32 h4
  have h115 : EE F C F A := «lemma:radiiequal» J F P Q C A h1 h32 h2
  have h116 : EE F C F B := «lemma:radiiequal» J F P Q C B h1 h32 h3
  have h117 : EE F C F E := «lemma:radiiequal» J F P Q C E h1 h32 h5
  have h118 : EE F E F B := «lemma:radiiequal» J F P Q E B h1 h5 h3
  have h119 : EE F E F C := «lemma:radiiequal» J F P Q E C h1 h5 h32
  have h120 : EE F E F D := «lemma:radiiequal» J F P Q E D h1 h5 h4
  have h121 : EE F D F B := «lemma:radiiequal» J F P Q D B h1 h4 h3
  have h122 : EE F D F C := «lemma:radiiequal» J F P Q D C h1 h4 h32
  have h123 : NC A B C := «lemma:circleNC» F A B C h109 h110 (by bk) (by bk) (by bk) h92
  have h124 : NC A C D := «lemma:circleNC» F A C D h110 h111 (by bk) (by bk) (by bk) (by bk)
  have h125 : NC B C D := «lemma:circleNC» F B C D h112 h113 (by bk) h92 (by bk) (by bk)
  have h126 : NC E B C := «lemma:circleNC» F E B C h118 h119 (by bk) (by bk) (by bk) h92
  have h127 : NC E C D := «lemma:circleNC» F E C D h119 h120 (by bk) (by bk) (by bk) (by bk)
  have h141 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h143 : RA A C H := «lemma:ray4» A H C (Or.inl (show BE A H C by bk)) (by bk)
  have h145 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h147 : EA B A C B A H := «lemma:equalangleshelper» B A C B A C B H (by bk) h141 h143
  have h149 : EA C A D H A D := «lemma:equalangleshelper» C A D C A D H D (by bk) h143 h145
  have h150 : AS B A C C A D B A D := ⟨H, h147, h149, h67⟩
  have h152 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h154 : RA E C K := «lemma:ray4» E K C (Or.inl (show BE E K C by bk)) (by bk)
  have h156 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h158 : EA B E C B E K := «lemma:equalangleshelper» B E C B E C B K (by bk) h152 h154
  have h160 : EA C E D K E D := «lemma:equalangleshelper» C E D C E D K D (by bk) h154 h156
  have h161 : AS B E C C E D B E D := ⟨K, h158, h160, h74⟩
  have h162 : CO B C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h163 : SS A A B C := «lemma:samesidereflexive» B C A (by bk)
  have h166 : RA C A F := «lemma:ray4» C F A (Or.inl (show BE C F A by bk)) (by bk)
  have h167 : SS A F B C := «lemma:sameside2» A A B C C F h163 h162 h166
  have h171 : RA C A H := «lemma:ray4» C H A (Or.inl (show BE C H A by bk)) (by bk)
  have h172 : SS A H B C := «lemma:sameside2» A A B C C H h163 h162 h171
  have h173 : CO B B C := Or.inl (show B = B by bk)
  have h174 : SS D D B C := «lemma:samesidereflexive» B C D h125
  have h176 : RA B D H := «lemma:ray4» B H D (Or.inl h67) (by bk)
  have h177 : SS D H B C := «lemma:sameside2» D D B C B H h174 h173 h176
  have h179 : SS E E B C := «lemma:samesidereflexive» B C E (by bk)
  have h182 : RA C E K := «lemma:ray4» C K E (Or.inl (show BE C K E by bk)) (by bk)
  have h183 : SS E K B C := «lemma:sameside2» E E B C C K h179 h162 h182
  have h186 : RA B D K := «lemma:ray4» B K D (Or.inl h74) (by bk)
  have h187 : SS D K B C := «lemma:sameside2» D D B C B K h174 h173 h186
  have h188 : SS A D B C := «lemma:samesidetransitive» A H B C D h172 (by bk)
  have h189 : SS A K B C := «lemma:samesidetransitive» A D B C K h188 h187
  have h190 : SS A E B C := «lemma:samesidetransitive» A K B C E h189 (by bk)
  have h191 : EA B A C B E C := «lemma:III.21A» J F P Q A B C E h1 h2 h3 h32 h5 h190 (by bk)
  have h192 : CO C C D := Or.inl (show C = C by bk)
  have h193 : SS A A C D := «lemma:samesidereflexive» C D A (by bk)
  have h194 : SS A F C D := «lemma:sameside2» A A C D C F h193 h192 h166
  have h196 : SS A H C D := «lemma:sameside2» A A C D C H h193 h192 h171
  have h197 : CO D C D := Or.inr (Or.inl (show D = D by bk))
  have h199 : SS B B C D := «lemma:samesidereflexive» C D B (by bk)
  have h202 : RA D B H := «lemma:ray4» D H B (Or.inl (show BE D H B by bk)) (by bk)
  have h203 : SS B H C D := «lemma:sameside2» B B C D D H h199 (by bk) h202
  have h205 : SS E E C D := «lemma:samesidereflexive» C D E (by bk)
  have h206 : SS E K C D := «lemma:sameside2» E E C D C K h205 h192 h182
  have h210 : RA D B K := «lemma:ray4» D K B (Or.inl (show BE D K B by bk)) (by bk)
  have h211 : SS B K C D := «lemma:sameside2» B B C D D K h199 (by bk) h210
  have h212 : SS A B C D := «lemma:samesidetransitive» A H C D B h196 (by bk)
  have h213 : SS A K C D := «lemma:samesidetransitive» A B C D K h212 h211
  have h214 : SS A E C D := «lemma:samesidetransitive» A K C D E h213 (by bk)
  have h215 : EA C A D C E D := «lemma:III.21A» J F P Q A C D E h1 h2 h32 h4 h5 h214 (by bk)
  have h216 : EA B A D B E D := «lemma:angleaddition» B A C C A D B A D B E C C E D B E D h150 h191 h215 h161
  exact h216

end Euclid
