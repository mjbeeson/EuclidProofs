import EuclidAuto.Basic
import EuclidAuto.L_3_5b
import EuclidAuto.L_3_6a
import EuclidAuto.L_NChelper
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearbetween
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_ray4
import EuclidAuto.Prop29
import EuclidAuto.Prop31short
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:32» (A B C D : 𝕄) (h1 : TR A B C) (h2 : BE B C D) :
    AS C A B A B C A C D := by
  have h3 : NC A B C := h1
  obtain ⟨F, h6⟩ := «lemma:extension» B A B A (by bk) (by bk)
  have h8 : CO B A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B A F by bk)))))
  have h11 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h14 : NC F B C := «lemma:NChelper» A B C F B h3 (by bk) h11 (by bk)
  obtain ⟨E, H, S, h16⟩ := «proposition:31short» F A B C (by bk) h14
  obtain ⟨G, h19⟩ := «lemma:extension» C B C B (by bk) (by bk)
  obtain ⟨J, h21⟩ := «lemma:extension» C A C A (by bk) (by bk)
  obtain ⟨K, h23⟩ := «lemma:extension» A C A C (by bk) (by bk)
  obtain ⟨M, h25⟩ := «lemma:extension» A B A B (by bk) (by bk)
  have h29 : PR E H A B := «lemma:collinearparallel» E H F B A (by bk) (by bk) (by bk)
  have h34 : CO C S A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C S A by bk)))))
  have h41 : CO A C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h42 : NC S C B := «lemma:NChelper» A C B S C (by bk) (by bk) h41 (by bk)
  have h44 : CO E S B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E S B by bk)))))
  have h47 : CO B S B := Or.inr (Or.inl (show B = B by bk))
  have h50 : NC B E C := «lemma:NChelper» B S C B E (by bk) h47 (by bk) (by bk)
  have h53 : CO B E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h55 : NC S E C := «lemma:NChelper» B E C S E h50 (by bk) h53 (by bk)
  have h57 : CO S C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h58 : CO C S A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C S A by bk)))))
  have h61 : NC C A E := «lemma:NChelper» S C E C A (by bk) h57 (by bk) (by bk)
  have h62 : CO A B M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B M by bk)))))
  have h67 : PR E H M A := «lemma:collinearparallel» E H B A M (by bk) (by bk) (by bk)
  have h82 : CO C E H := Or.inr (Or.inr (Or.inr (Or.inl (show BE E C H by bk))))
  have h83 : CO C E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h86 : NC H E A := «lemma:NChelper» C E A H E (by bk) h82 h83 (by bk)
  obtain ⟨Q, h88⟩ := «postulate:Pasch-outer» A S C E H (by bk) (by bk) (by bk)
  have h91 : CO E S Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E S Q by bk)))))
  have h95 : CO E B Q := «lemma:collinear4» S E B Q (by bk) (by bk) (by bk)
  obtain ⟨L, h99⟩ := «lemma:extension» H E C E (by bk) (by bk)
  have h102 : CO L E H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE L E H by bk)))))
  have h106 : CO A B M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B M by bk)))))
  have h132 : ¬(ME A M L H) := by
    intro h109
    obtain ⟨c, h110⟩ := id h109
    have h113 : CO H E L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H E L by bk)))))
    have h117 : CO H c E := «lemma:collinear4» L H c E (by bk) (by bk) (by bk)
    have h119 : CO A B M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B M by bk)))))
    have h124 : CO A B c := «lemma:collinear4» M A B c (by bk) (by bk) (by bk)
    have h125 : CO B A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B A F by bk)))))
    have h127 : CO B c F := «lemma:collinear4» A B c F h124 (by bk) (by bk)
    have h130 : ME E H F B := ⟨c, (show NE E H by bk), (show NE F B by bk), (show CO E H c by bk), (show CO F B c by bk)⟩
    obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h131'⟩ := (show PR E H F B by bk)
    have h131 : ¬(ME E H F B) := h131'.2.2.2.2.2.2.2.2.1
    exact h131 h130
  have h133 : BE B Q E := «lemma:collinearbetween» A B M L E H Q h106 h102 (by bk) (by bk) (by bk) (by bk) h132 (by bk) (by bk)
  have h135 : CO A Q H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A Q H by bk)))))
  have h138 : CO A H H := Or.inr (Or.inr (Or.inl (show H = H by bk)))
  have h140 : NC Q H E := «lemma:NChelper» A H E Q H (by bk) (by bk) h138 (by bk)
  have h143 : CO Q E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h145 : NC B E H := «lemma:NChelper» Q E H B E (by bk) (by bk) h143 (by bk)
  obtain ⟨T, h146⟩ := «postulate:Pasch-inner» B Q E H C h133 (by bk) h145
  have h151 : BE A T H := «lemma:3.5b» A Q H T (by bk) (by bk)
  have h152 : CO B T C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B T C by bk)))))
  have h155 : OS A C B H := ⟨T, h151, (show CO C B T by bk), (show NC C B A by bk)⟩
  have h156 : OS H C B A := «lemma:oppositesidesymmetric» A C B H h155
  have h161 : EA A C E B A C := «lemma:equalanglesflip» E C A C A B (by bk)
  have h162 : (EA H C B C B A) ∧ (EA D C E C B A) ∧ (RT E C B C B A) := «proposition:29» H E M A C B D (by bk) (by bk) (by bk) (by bk) h156
  have h165 : EA D C E A B C := «lemma:equalanglestransitive» D C E C B A A B C (by bk) (by bk)
  have h168 : BE T C D := «lemma:3.6a» B T C D (by bk) (by bk)
  have h172 : CO B C D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B C D by bk)))))
  have h173 : NC T D A := «lemma:NChelper» B C A T D (by bk) (by bk) h172 (by bk)
  have h175 : CO A T A := Or.inr (Or.inl (show A = A by bk))
  have h176 : CO A T H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h151))))
  have h178 : NC A H D := «lemma:NChelper» A T D A H (by bk) h175 h176 (by bk)
  obtain ⟨R, h182⟩ := «postulate:Pasch-outer» D C T H A (by bk) (by bk) (by bk)
  have h185 : RA C E R := ⟨H, (show BE H C R by bk), (show BE H C E by bk)⟩
  have h186 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h191 : EA B A C A C R := «lemma:equalangleshelper» B A C A C E A R (by bk) h186 h185
  have h194 : EA C A B A C R := «lemma:equalanglestransitive» C A B B A C A C R (by bk) h191
  have h196 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h198 : EA A B C D C R := «lemma:equalangleshelper» A B C D C E D R (by bk) h196 h185
  have h200 : CO D R A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D R A by bk)))))
  have h203 : CO A D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h206 : NC R D H := «lemma:NChelper» A D H R D (by bk) (by bk) h203 (by bk)
  have h208 : CO H C R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H C R by bk)))))
  have h211 : CO R H R := Or.inr (Or.inl (show R = R by bk))
  have h214 : NC R C D := «lemma:NChelper» R H D R C (by bk) h211 (by bk) (by bk)
  have h217 : EA A B C R C D := «lemma:equalanglestransitive» A B C D C R R C D h198 (by bk)
  have h219 : AS C A B A B C A C D := ⟨R, h194, h217, (show BE A R D by bk)⟩
  exact h219

end Euclid
