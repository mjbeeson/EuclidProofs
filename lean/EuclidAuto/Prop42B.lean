import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_interior5
import EuclidAuto.L_layoff
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_ray5
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidecollinear
import EuclidAuto.L_samesideflip
import EuclidAuto.L_samesidetransitive
import EuclidAuto.Prop04
import EuclidAuto.Prop23C
import EuclidAuto.Prop42
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:42B» (a b c e J D K B E C R : 𝕄) (h1 : TR a b c) (h2 : MI b e c) (h3 : NC J D K) (h4 : MI B E C) (h5 : EE E C e c) (h6 : NC R E C) :
    ∃ X Z, (PG X E C Z) ∧ (EF a b e c X E C Z) ∧ (EA C E X J D K) ∧ (SS R X E C) := by
  have h7 : (BE B E C) ∧ (EE B E E C) := h4
  have h9 : (BE b e c) ∧ (EE b e e c) := h2
  have h13 : NC a b c := h1
  have h15 : CO B E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B E C by bk)))))
  have h18 : CO E C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h19 : NC B C R := «lemma:NChelper» E C R B C (by bk) (by bk) h18 (by bk)
  obtain ⟨P, H, h20⟩ := «proposition:23C» B C a b c R (by bk) h13 h19
  have h26 : EE B E e c := «lemma:congruencetransitive» B E E C e c (by bk) (by bk)
  have h28 : EE E C e c := «lemma:congruencetransitive» E C B E e c (by bk) h26
  have h29 : EE B E e c := «lemma:congruencetransitive» B E E C e c (by bk) h28
  have h31 : EE B E b e := «lemma:congruencetransitive» B E e c b e h29 (by bk)
  have h32 : EE B C b c := «cn:sumofparts» B E b e C c h31 h28 (by bk) (by bk)
  have h34 : RA B H C := «lemma:ray5» B C H (by bk)
  obtain ⟨v1_X, v2_U, v3_V, h35'⟩ := (show SS P R B C by bk)
  have h35 : NC B C P := h35'.2.2.2.2.1
  have h37 : NC a b c := h1
  obtain ⟨A, h39⟩ := «lemma:layoff» B P b a (by bk) (by bk)
  have h42 : EA a b c A B C := «lemma:equalangleshelper» a b c P B H A C (by bk) (by bk) h34
  have h44 : NC A B C := «lemma:equalanglesNC» a b c A B C h42
  have h45 : TR A B C := h44
  have h46 : EE A C a c := («proposition:04» B A b a C c (by bk) h32 (by bk)).1
  have h51 : EE E A e a := «lemma:interior5» B E C b e c A a (by bk) (by bk) (by bk) h28 (by bk) (by bk)
  have h55 : CO B E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B E C by bk)))))
  have h59 : CO B C B := Or.inr (Or.inl (show B = B by bk))
  have h61 : NC B E A := «lemma:NChelper» B C A B E (by bk) h59 (by bk) (by bk)
  have h63 : CO b e c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE b e c by bk)))))
  have h67 : CO b c b := Or.inr (Or.inl (show b = b by bk))
  have h69 : NC b e a := «lemma:NChelper» b c a b e (by bk) h67 (by bk) (by bk)
  have h71 : TR A E B := (show NC A E B by bk)
  have h72 : TC A E B a e b := ⟨(show EE A E a e by bk), (show EE E B e b by bk), (show EE A B a b by bk), h71⟩
  have h73 : ET A E B a e b := «axiom:congruentequal» A E B a e b h72
  have h81 : CO C B C := Or.inr (Or.inl (show C = C by bk))
  have h82 : NC C E A := «lemma:NChelper» C B A C E (by bk) h81 (by bk) (by bk)
  have h84 : TR A E C := (show NC A E C by bk)
  have h85 : TC A E C a e c := ⟨(show EE A E a e by bk), (show EE E C e c by bk), (show EE A C a c by bk), h84⟩
  have h86 : ET A E C a e c := «axiom:congruentequal» A E C a e c h85
  have h88 : CO A E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h89 : OS B A E C := ⟨E, (show BE B E C by bk), h88, (show NC A E B by bk)⟩
  have h91 : CO a e e := Or.inr (Or.inr (Or.inl (show e = e by bk)))
  have h92 : OS b a e c := ⟨e, (show BE b e c by bk), h91, (show NC a e b by bk)⟩
  have h93 : EF A B E C a b e c := «axiom:paste3» A E B a e b C c E e h73 h86 (by bk) (Or.inr (Or.inr ((show E = E by bk)))) (by bk) (Or.inr (Or.inr ((show e = e by bk))))
  have h94 : EF a b e c A B E C := «axiom:EFsymmetric» A B E C a b e c h93
  obtain ⟨F, G, h95⟩ := «proposition:42» A B C J D K E h45 h3 h4
  have h98 : EF a b e c F E C G := «axiom:EFtransitive» a b e c A B E C F E C G h94 (by bk)
  have h105 : CO B B C := Or.inl (show B = B by bk)
  have h106 : SS R A B C := «lemma:sameside2» R P B C B A (by bk) h105 (by bk)
  have h107 : SS R A C B := «lemma:samesideflip» R A B C h106
  have h108 : SS R A C E := «lemma:samesidecollinear» R A C B E h107 (by bk) (by bk)
  have h110 : SS A R E C := «lemma:samesideflip» A R C E (by bk)
  have h113 : PR F G E C := (show PG F E C G by bk).2
  have h129 : SS R F E C := by
    have hor : (A = F) ∨ (NE A F) := Classical.byCases (fun h : A = F => Or.inl h) (fun h => Or.inr h)
    rcases hor with h117 | h121
    · have h118 : SS R A E C := «lemma:samesideflip» R A C E h108
      have h119 : SS R F E C := by subst h117; exact h118
      exact h119
    · have h122 : PR E C A F := «lemma:collinearparallel» E C G F A (by bk) (by bk) h121
      have h124 : TP E C F A := «lemma:paralleldef2B» E C F A (by bk)
      have h125 : SS F A E C := h124.2.2.2
      have h126 : SS F R E C := «lemma:samesidetransitive» F A E C R h125 h110
      exact (show SS R F E C by bk)
  exact ⟨F, G, (show (PG F E C G) ∧ (EF a b e c F E C G) ∧ (EA C E F J D K) ∧ (SS R F E C) by bk)⟩

end Euclid
