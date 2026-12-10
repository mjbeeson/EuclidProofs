import EuclidAuto.Basic
import EuclidAuto.L_21helper
import EuclidAuto.L_NChelper
import EuclidAuto.L_TTflip
import EuclidAuto.L_TTflip2
import EuclidAuto.L_TTorder
import EuclidAuto.L_TTtransitive
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_angleordertransitive
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.Prop16
import EuclidAuto.Prop20
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:21» (A B C E D : 𝕄) (h1 : TR A B C) (h2 : BE A E C) (h3 : BE B D E) :
    (TT B A A C B D D C) ∧ (AO B A C B D C) := by
  have h5 : NC A B C := h1
  have h6 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  have h11 : CO A C A := Or.inr (Or.inl (show A = A by bk))
  have h12 : NC A E B := «lemma:NChelper» A C B A E (by bk) h11 (by bk) (by bk)
  have h14 : TR A B E := (show NC A B E by bk)
  have h15 : TG B A A E B E := «proposition:20» A B E h14
  have h16 : TT B A A C B E E C := «lemma:21helper» B A E C h15 h2
  have h18 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  have h21 : CO A C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h23 : NC E C B := «lemma:NChelper» A C B E C (by bk) (by bk) h21 (by bk)
  have h25 : CO E D B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E D B by bk)))))
  have h28 : CO E B E := Or.inr (Or.inl (show E = E by bk))
  have h30 : NC E D C := «lemma:NChelper» E B C E D (by bk) h28 (by bk) (by bk)
  have h32 : TR E C D := (show NC E C D by bk)
  have h33 : TG C E E D C D := «proposition:20» E C D h32
  have h34 : TT C E E B C D D B := «lemma:21helper» C E D B h33 (by bk)
  have h35 : TT E B C E C D D B := «lemma:TTorder» C E E B C D D B h34
  have h36 : TT B E E C C D D B := «lemma:TTflip» E B C E C D D B h35
  have h37 : TT B A A C C D D B := «lemma:TTtransitive» B A A C B E E C C D D B h16 h36
  have h38 : TT B A A C B D D C := «lemma:TTflip2» B A A C C D D B h37
  have h41 : TR C E D := (show NC C E D by bk)
  have h42 : AO D E C C D B := («proposition:16» C E D B h41 (by bk)).2
  have h45 : CO E B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h46 : CO E D B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E D B by bk)))))
  have h50 : NC D B C := «lemma:NChelper» E B C D B (by bk) (by bk) h45 (by bk)
  have h52 : TR B A E := (show NC B A E by bk)
  have h53 : AO E A B B E C := («proposition:16» B A E C h52 h2).2
  have h55 : AO B A E B E C := «lemma:angleorderrespectscongruence2» E A B B E C B A E h53 (by bk)
  have h58 : AO B A E C E B := «lemma:angleorderrespectscongruence» B A E B E C C E B h55 (by bk)
  have h60 : RA A E C := «lemma:ray4» A C E (Or.inr (Or.inr (h2))) (by bk)
  have h61 : RA A C E := «lemma:ray5» A E C h60
  have h63 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h66 : EA B A C B A E := «lemma:equalangleshelper» B A C B A C B E (by bk) h63 h61
  have h68 : RA E D B := «lemma:ray4» E B D (Or.inr (Or.inr ((show BE E D B by bk)))) (by bk)
  have h70 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h73 : EA C E D C E B := «lemma:equalangleshelper» C E D C E D C B (by bk) h70 h68
  have h74 : AO B A E C E D := «lemma:angleorderrespectscongruence» B A E C E B C E D h58 h73
  have h75 : AO B A C C E D := «lemma:angleorderrespectscongruence2» B A E C E D B A C h74 h66
  have h78 : AO B A C D E C := «lemma:angleorderrespectscongruence» B A C C E D D E C h75 (by bk)
  have h79 : AO B A C C D B := «lemma:angleordertransitive» B A C D E C C D B h78 h42
  have h82 : AO B A C B D C := «lemma:angleorderrespectscongruence» B A C C D B B D C h79 (by bk)
  exact (show (TT B A A C B D D C) ∧ (AO B A C B D C) by bk)

end Euclid
