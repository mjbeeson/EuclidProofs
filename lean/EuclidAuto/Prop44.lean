import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_PGrotate
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_parallelNC
import EuclidAuto.L_planeseparation
import EuclidAuto.L_samesidecollinear
import EuclidAuto.L_samesideflip
import EuclidAuto.Prop10
import EuclidAuto.Prop23C
import EuclidAuto.Prop42B
import EuclidAuto.Prop44A
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:44» (a b c J D N A B R : 𝕄) (h1 : TR a b c) (h2 : NC J D N) (h3 : NC A B R) :
    ∃ X Y Z, (PG A B X Y) ∧ (EA A B X J D N) ∧ (EF a b Z c A B X Y) ∧ (MI b Z c) ∧ (OS X A B R) := by
  have h5 : NC a b c := h1
  obtain ⟨m, h7⟩ := «proposition:10» b c (by bk)
  have h11 : MI b m c := ⟨(show BE b m c by bk), (show EE b m m c by bk)⟩
  obtain ⟨E, h13⟩ := «lemma:extension» A B m c (by bk) (by bk)
  have h17 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B E by bk)))))
  have h20 : CO B A B := Or.inr (Or.inl (show B = B by bk))
  have h22 : NC B E R := «lemma:NChelper» B A R B E (by bk) h20 (by bk) (by bk)
  obtain ⟨g, e, h23⟩ := «proposition:23C» B E J D N R (by bk) h2 h22
  obtain ⟨P, h25⟩ := «lemma:extension» B A B A (by bk) (by bk)
  obtain ⟨Q, h29⟩ := «lemma:extension» E B b m (by bk) (by bk)
  have h33 : EE B Q m c := «lemma:congruencetransitive» B Q b m m c (by bk) (by bk)
  have h35 : EE B Q B E := «lemma:congruencetransitive» B Q m c B E h33 (by bk)
  have h38 : MI Q B E := ⟨(show BE Q B E by bk), (show EE Q B B E by bk)⟩
  have h41 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B E by bk)))))
  have h44 : NC B E R := «lemma:NChelper» B A R B E (by bk) h20 (by bk) (by bk)
  obtain ⟨G, F, h46⟩ := «proposition:42B» a b c m J D N Q B E R h1 h11 h2 h38 (by bk) (by bk)
  have h48 : PG B E F G := «lemma:PGrotate» G B E F (by bk)
  obtain ⟨M, L, h52⟩ := «proposition:44A» B E F G J D N A h48 (by bk) (by bk)
  have h58 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h59 : PR G B E F := (show PG G B E F by bk).1
  have h60 : NC G B E := («lemma:parallelNC» G B E F h59).1
  have h64 : CO E B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h65 : NC A B G := «lemma:NChelper» E B G A B (by bk) (by bk) h64 (by bk)
  have h66 : OS G A B M := ⟨B, (show BE G B M by bk), h58, h65⟩
  have h67 : EF a b m c B E F G := («axiom:EFpermutation» a b m c G B E F (by bk)).1
  have h68 : EF a b m c L M B A := «axiom:EFtransitive» a b m c B E F G L M B A h67 (by bk)
  have h69 : EF a b m c A B M L := («axiom:EFpermutation» a b m c L M B A h68).2.1
  have h71 : SS R G B A := «lemma:samesidecollinear» R G B E A (by bk) (by bk) (by bk)
  have h72 : SS R G A B := «lemma:samesideflip» R G B A h71
  have h73 : OS R A B M := «lemma:planeseparation» R G A B M h72 h66
  have h74 : OS M A B R := «lemma:oppositesidesymmetric» R A B M h73
  exact ⟨M, L, m, (show (PG A B M L) ∧ (EA A B M J D N) ∧ (EF a b m c A B M L) ∧ (MI b m c) ∧ (OS M A B R) by bk)⟩

end Euclid
