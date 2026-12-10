import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_crossbar
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_ray2
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.Prop16
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:17» (A B C : 𝕄) (h1 : TR A B C) :
    ∃ X Y Z, AS A B C B C A X Y Z := by
  have h2 : NC A B C := h1
  obtain ⟨D, h4⟩ := «lemma:extension» B C B C (by bk) (by bk)
  have h7 : CO B C D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B C D by bk)))))
  have h9 : CO B C B := Or.inr (Or.inl (show B = B by bk))
  have h11 : NC B D A := «lemma:NChelper» B C A B D (by bk) h9 h7 (by bk)
  have h13 : AO C B A A C D := («proposition:16» A B C D h1 (by bk)).2
  have h15 : AO A B C A C D := «lemma:angleorderrespectscongruence2» C B A A C D A B C h13 (by bk)
  obtain ⟨a, e, d, h16⟩ := id h15
  have h21 : RA C a A := «lemma:ray5» C A a (by bk)
  have h22 : RA C d D := «lemma:ray5» C D d (by bk)
  have h23 : CO B C D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B C D by bk)))))
  have h25 : CO B C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h28 : NC C D A := «lemma:NChelper» B C A C D (by bk) h25 h23 (by bk)
  have h29 : CO C D C := Or.inr (Or.inl (show C = C by bk))
  have h30 : CO C D d := «lemma:rayimpliescollinear» C D d (by bk)
  have h31 : NE C d := «lemma:ray2» C d D h22
  have h32 : NC C d A := «lemma:NChelper» C D A C d h28 h29 h30 h31
  have h34 : CO C A a := «lemma:rayimpliescollinear» C A a (by bk)
  have h35 : CO C A C := Or.inr (Or.inl (show C = C by bk))
  have h36 : NE C a := «lemma:ray2» C a A h21
  have h37 : NC C a d := «lemma:NChelper» C A d C a (by bk) h35 h34 h36
  have h40 : TR a C d := (show NC a C d by bk)
  obtain ⟨E, h41⟩ := «lemma:crossbar» a C d e A D h40 (by bk) h21 h22
  have h43 : RA C E e := «lemma:ray5» C e E (by bk)
  have h45 : CO A E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E D by bk)))))
  have h48 : CO D A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h51 : NC E A C := «lemma:NChelper» D A C E A (by bk) (by bk) h48 (by bk)
  have h54 : CO C E e := «lemma:rayimpliescollinear» C E e h43
  have h56 : CO C E C := Or.inr (Or.inl (show C = C by bk))
  have h57 : NE C e := «lemma:ray2» C e E (by bk)
  have h58 : NC C e A := «lemma:NChelper» C E A C e (by bk) h56 h54 h57
  have h60 : CO C A a := «lemma:rayimpliescollinear» C A a (by bk)
  have h62 : CO A C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h63 : NE C a := «lemma:ray2» C a A h21
  have h65 : NC a C e := «lemma:NChelper» A C e a C (by bk) (by bk) h62 (by bk)
  have h68 : EA a C e A C E := «lemma:equalangleshelper» a C e a C e A E (by bk) h21 (by bk)
  have h70 : NE C e := «lemma:ray2» C e E (by bk)
  have h71 : RA C e e := «lemma:ray4» C e e (Or.inr (Or.inl (show e = e by bk))) h70
  have h73 : EA A C e a C e := «lemma:equalangleshelper» A C e A C e a e (by bk) (by bk) h71
  have h74 : EA A B C a C e := «lemma:equalanglestransitive» A B C A C e a C e (by bk) h73
  have h75 : EA A B C A C E := «lemma:equalanglestransitive» A B C a C e A C E h74 h68
  obtain ⟨F, h77⟩ := «postulate:Pasch-inner» A E D B C (by bk) (by bk) (by bk)
  have h81 : CO A F C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A F C by bk)))))
  have h83 : CO A C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h85 : NC F C B := «lemma:NChelper» A C B F C (by bk) (by bk) h83 (by bk)
  have h89 : EA A B C E C A := «lemma:equalanglestransitive» A B C A C E E C A h75 (by bk)
  have h93 : RA C F A := «lemma:ray4» C A F (Or.inr (Or.inr ((show BE C F A by bk)))) (by bk)
  have h94 : RA C A F := «lemma:ray5» C F A h93
  have h97 : RA C E E := «lemma:ray4» C E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
  have h98 : EA E C A E C F := «lemma:equalangleshelper» E C A E C A E F (by bk) h97 h94
  have h99 : EA A B C E C F := «lemma:equalanglestransitive» A B C E C A E C F h89 h98
  have h103 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h104 : EA B C A B C F := «lemma:equalangleshelper» B C A B C A B F (by bk) h103 h94
  have h106 : EA B C A F C B := «lemma:equalanglestransitive» B C A B C F F C B h104 (by bk)
  have h107 : AS A B C B C A E C B := ⟨F, h99, h106, (show BE E F B by bk)⟩
  exact ⟨E, C, B, h107⟩

end Euclid
