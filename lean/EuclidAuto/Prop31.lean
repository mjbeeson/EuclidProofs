import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_betweennesspreserved
import EuclidAuto.L_collinear4
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_pointreflectionisometry
import EuclidAuto.L_ray4
import EuclidAuto.Prop10
import EuclidAuto.Prop27
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:31» (B D C A : 𝕄) (h1 : BE B D C) (h2 : NC B C A) :
    ∃ X Y Z, (BE X A Y) ∧ (EA Y A D A D B) ∧ (EA Y A D B D A) ∧ (EA D A Y B D A) ∧ (EA X A D A D C) ∧ (EA X A D C D A) ∧ (EA D A X C D A) ∧ (PR X Y B C) ∧ (EE X A D C) ∧ (EE A Y B D) ∧ (EE A Z Z D) ∧ (EE X Z Z C) ∧ (EE B Z Z Y) ∧ (BE X Z C) ∧ (BE B Z Y) ∧ (BE A Z D) := by
  have h3 : CO B D C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  have h7 : NE A D := by
    intro h4
    have h5 : CO B A C := by subst h4; exact h3
    exact nc_co_false h2 (show CO B C A by bk)
  obtain ⟨M, h8⟩ := «proposition:10» A D h7
  have h14 : CO C B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h17 : NC B D A := «lemma:NChelper» C B A B D (by bk) h14 (by bk) (by bk)
  have h18 : CO B D C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  have h20 : CO B D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h23 : NC C D A := «lemma:NChelper» B D A C D h17 h18 h20 (by bk)
  have h25 : CO A M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A M D by bk)))))
  have h28 : CO A D A := Or.inr (Or.inl (show A = A by bk))
  have h30 : NC A M C := «lemma:NChelper» A D C A M (by bk) h28 (by bk) (by bk)
  have h34 : NE C M := by
    intro h31
    have h32 : CO A C M := Or.inr (Or.inr (Or.inl h31))
    exact nc_co_false h30 (show CO A M C by bk)
  obtain ⟨E, h36⟩ := «lemma:extension» C M M C h34 (by bk)
  have h41 : MI C M E := ⟨(show BE C M E by bk), (show EE C M M E by bk)⟩
  have h44 : NC A M B := «lemma:NChelper» A D B A M (by bk) h28 (by bk) (by bk)
  have h48 : NE B M := by
    intro h45
    have h46 : CO A B M := Or.inr (Or.inr (Or.inl h45))
    exact nc_co_false h44 (show CO A M B by bk)
  obtain ⟨F, h50⟩ := «lemma:extension» B M M B h48 (by bk)
  have h55 : MI B M F := ⟨(show BE B M F by bk), (show EE B M M F by bk)⟩
  have h59 : MI D M A := ⟨(show BE D M A by bk), (show EE D M M A by bk)⟩
  have h63 : EE B D F A := «lemma:pointreflectionisometry» B M F D A h55 h59 (by bk)
  have h64 : EE D C A E := «lemma:pointreflectionisometry» D M A C E h59 h41 (by bk)
  have h65 : EE B C F E := «lemma:pointreflectionisometry» B M F C E h55 h41 (by bk)
  have h67 : BE F A E := «lemma:betweennesspreserved» B D F A C E h63 h65 h64 (by bk)
  have h71 : RA A F F := «lemma:ray4» A F F (Or.inr (Or.inl (show F = F by bk))) (by bk)
  have h75 : RA D B B := «lemma:ray4» D B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h78 : RA D A A := «lemma:ray4» D A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h81 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h83 : CO B M F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B M F by bk)))))
  have h85 : CO B M M := Or.inr (Or.inr (Or.inl (show M = M by bk)))
  have h88 : NC F M A := «lemma:NChelper» B M A F M (by bk) h83 h85 (by bk)
  have h90 : CO A M A := Or.inr (Or.inl (show A = A by bk))
  have h91 : CO A M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A M D by bk)))))
  have h92 : NC A D F := «lemma:NChelper» A M F A D (by bk) h90 h91 (by bk)
  have h96 : MI A M D := ⟨(show BE A M D by bk), (show EE A M M D by bk)⟩
  have h98 : EE B A F D := «lemma:pointreflectionisometry» B M F A D (by bk) h96 (by bk)
  have h105 : EE A D D A := «cn:equalityreverse» A D
  have h106 : EA F A D B D A := ⟨F, D, B, A, (show RA A F F by bk), (show RA A D D by bk), (show RA D B B by bk), (show RA D A A by bk), (show EE A F D B by bk), h105, (show EE F D B A by bk), (show NC F A D by bk)⟩
  have h107 : NC B D A := «lemma:NChelper» C B A B D (by bk) h14 (by bk) (by bk)
  have h109 : EA F A D A D B := «lemma:equalanglestransitive» F A D B D A A D B h106 (by bk)
  have h114 : EA A D B D A F := «lemma:equalanglestransitive» A D B F A D D A F (by bk) (by bk)
  have h118 : EA D A F B D A := «lemma:equalanglestransitive» D A F A D B B D A (by bk) (by bk)
  have h119 : OS B A D F := ⟨M, (show BE B M F by bk), (show CO A D M by bk), (show NC A D B by bk)⟩
  have h120 : OS F A D B := «lemma:oppositesidesymmetric» B A D F h119
  have h123 : PR F E C B := «proposition:27» F A E C D B (by bk) (by bk) h109 h120
  have h134 : RA A E E := «lemma:ray4» A E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
  have h137 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h140 : MI E M C := ⟨(show BE E M C by bk), (show EE E M M C by bk)⟩
  have h154 : NE E D := by
    intro h142
    have h143 : BE C M D := by have hr := (show BE C M E by bk); subst h142; exact hr
    have h144 : CO C M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h143))))
    have h146 : CO A M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A M D by bk)))))
    have h149 : CO D C A := «lemma:collinear4» M D C A (by bk) (by bk) (by bk)
    have h152 : CO C A B := «lemma:collinear4» D C A B h149 (by bk) (by bk)
    exact nc_co_false h2 (show CO B C A by bk)
  have h157 : EE E D C A := «lemma:pointreflectionisometry» E M C D A h140 (by bk) h154
  have h158 : EE A E D C := «lemma:pointreflectionisometry» A M D E C h96 h140 (by bk)
  have h159 : CO E A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E A F by bk)))))
  have h162 : CO F A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h163 : NC E A D := «lemma:NChelper» F A D E A (by bk) (by bk) h162 (by bk)
  have h170 : EA E A D C D A := ⟨E, D, C, A, (show RA A E E by bk), (show RA A D D by bk), h137, (show RA D A A by bk), (show EE A E D C by bk), (show EE A D D A by bk), (show EE E D C A by bk), h163⟩
  have h173 : EA E A D A D C := «lemma:equalanglestransitive» E A D C D A A D C h170 (by bk)
  have h176 : EA D A E C D A := «lemma:equalanglestransitive» D A E E A D C D A (by bk) h170
  have h177 : (BE E A F) ∧ (EA F A D A D B) ∧ (EA F A D B D A) ∧ (EA D A F B D A) ∧ (EA E A D A D C) ∧ (EA E A D C D A) ∧ (EA D A E C D A) ∧ (PR E F B C) ∧ (EE E A D C) ∧ (EE A F B D) ∧ (EE A M M D) ∧ (EE E M M C) ∧ (EE B M M F) ∧ (BE E M C) ∧ (BE B M F) ∧ (BE A M D) := ⟨(show BE E A F by bk), h109, h106, h118, h173, h170, h176, (show PR E F B C by bk), (show EE E A D C by bk), (show EE A F B D by bk), (show EE A M M D by bk), (show EE E M M C by bk), (show EE B M M F by bk), (show BE E M C by bk), (show BE B M F by bk), (show BE A M D by bk)⟩
  exact ⟨E, F, M, h177⟩

end Euclid
