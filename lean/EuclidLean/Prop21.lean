import EuclidLean.Basic
import EuclidLean.L_21helper
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_TTflip
import EuclidLean.L_TTflip2
import EuclidLean.L_TTorder
import EuclidLean.L_TTtransitive
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_angleordertransitive
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.Prop16
import EuclidLean.Prop20

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:21» (A B C E D : 𝕄) (h1 : TR A B C) (h2 : BE A E C) (h3 : BE B D E) :
    (TT B A A C B D D C) ∧ (AO B A C B D C) := by
  have h4 : BE E D B := «axiom:betweennesssymmetry» B D E h3
  have h5 : NC A B C := h1
  have h6 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  have h7 : CO A C E := («lemma:collinearorder» A E C h6).2.2.2.1
  have h8 : NE A E := («lemma:betweennotequal» A E C h2).2.1
  have h9 : NC A C B := («lemma:NCorder» A B C h5).2.2.2.1
  have h10 : A = A := «cn:equalityreflexive» A
  have h11 : CO A C A := Or.inr (Or.inl h10)
  have h12 : NC A E B := «lemma:NChelper» A C B A E h9 h11 h7 h8
  have h13 : NC A B E := («lemma:NCorder» A E B h12).2.2.2.1
  have h14 : TR A B E := h13
  have h15 : TG B A A E B E := «proposition:20» A B E h14
  have h16 : TT B A A C B E E C := «lemma:21helper» B A E C h15 h2
  have h17 : NC A C B := («lemma:NCorder» A B C h5).2.2.2.1
  have h18 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  have h19 : CO A C E := («lemma:collinearorder» A E C h18).2.2.2.1
  have h20 : C = C := «cn:equalityreflexive» C
  have h21 : CO A C C := Or.inr (Or.inr (Or.inl h20))
  have h22 : NE E C := («lemma:betweennotequal» A E C h2).1
  have h23 : NC E C B := «lemma:NChelper» A C B E C h17 h19 h21 h22
  have h24 : NC E B C := («lemma:NCorder» E C B h23).2.2.2.1
  have h25 : CO E D B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  have h26 : CO E B D := («lemma:collinearorder» E D B h25).2.2.2.1
  have h27 : E = E := «cn:equalityreflexive» E
  have h28 : CO E B E := Or.inr (Or.inl h27)
  have h29 : NE E D := («lemma:betweennotequal» E D B h4).2.1
  have h30 : NC E D C := «lemma:NChelper» E B C E D h24 h28 h26 h29
  have h31 : NC E C D := («lemma:NCorder» E D C h30).2.2.2.1
  have h32 : TR E C D := h31
  have h33 : TG C E E D C D := «proposition:20» E C D h32
  have h34 : TT C E E B C D D B := «lemma:21helper» C E D B h33 h4
  have h35 : TT E B C E C D D B := «lemma:TTorder» C E E B C D D B h34
  have h36 : TT B E E C C D D B := «lemma:TTflip» E B C E C D D B h35
  have h37 : TT B A A C C D D B := «lemma:TTtransitive» B A A C B E E C C D D B h16 h36
  have h38 : TT B A A C B D D C := «lemma:TTflip2» B A A C C D D B h37
  have h39 : BE E D B := h4
  have h40 : NC C E D := («lemma:NCorder» E C D h31).1
  have h41 : TR C E D := h40
  have h42 : AO D E C C D B := («proposition:16» C E D B h41 h39).2
  have h43 : NC E B C := («lemma:NCorder» E C B h23).2.2.2.1
  have h44 : B = B := «cn:equalityreflexive» B
  have h45 : CO E B B := Or.inr (Or.inr (Or.inl h44))
  have h46 : CO E D B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h39))))
  have h47 : CO E B D := («lemma:collinearorder» E D B h46).2.2.2.1
  have h48 : NE B D := («lemma:betweennotequal» B D E h3).2.1
  have h49 : NE D B := «lemma:inequalitysymmetric» B D h48
  have h50 : NC D B C := «lemma:NChelper» E B C D B h43 h47 h45 h49
  have h51 : NC B A E := («lemma:NCorder» A B E h13).1
  have h52 : TR B A E := h51
  have h53 : AO E A B B E C := («proposition:16» B A E C h52 h2).2
  have h54 : EA B A E E A B := «lemma:ABCequalsCBA» B A E h51
  have h55 : AO B A E B E C := «lemma:angleorderrespectscongruence2» E A B B E C B A E h53 h54
  have h56 : NC C E B := («lemma:NCorder» E C B h23).1
  have h57 : EA C E B B E C := «lemma:ABCequalsCBA» C E B h56
  have h58 : AO B A E C E B := «lemma:angleorderrespectscongruence» B A E B E C C E B h55 h57
  have h59 : NE A E := («lemma:betweennotequal» A E C h2).2.1
  have h60 : RA A E C := «lemma:ray4» A C E (Or.inr (Or.inr (h2))) h59
  have h61 : RA A C E := «lemma:ray5» A E C h60
  have h62 : NE A B := («lemma:NCdistinct» A B E h13).1
  have h63 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h44)) h62
  have h64 : NC B A C := («lemma:NCorder» A B C h5).1
  have h65 : EA B A C B A C := «lemma:equalanglesreflexive» B A C h64
  have h66 : EA B A C B A E := «lemma:equalangleshelper» B A C B A C B E h65 h63 h61
  have h67 : BE E D B := «axiom:betweennesssymmetry» B D E h3
  have h68 : RA E D B := «lemma:ray4» E B D (Or.inr (Or.inr (h67))) h29
  have h69 : C = C := «cn:equalityreflexive» C
  have h70 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl h69)) h22
  have h71 : NC C E D := («lemma:NCorder» E C D h31).1
  have h72 : EA C E D C E D := «lemma:equalanglesreflexive» C E D h71
  have h73 : EA C E D C E B := «lemma:equalangleshelper» C E D C E D C B h72 h70 h68
  have h74 : AO B A E C E D := «lemma:angleorderrespectscongruence» B A E C E B C E D h58 h73
  have h75 : AO B A C C E D := «lemma:angleorderrespectscongruence2» B A E C E D B A C h74 h66
  have h76 : NC D E C := («lemma:NCorder» E D C h30).1
  have h77 : EA D E C C E D := «lemma:ABCequalsCBA» D E C h76
  have h78 : AO B A C D E C := «lemma:angleorderrespectscongruence» B A C C E D D E C h75 h77
  have h79 : AO B A C C D B := «lemma:angleordertransitive» B A C D E C C D B h78 h42
  have h80 : NC B D C := («lemma:NCorder» D B C h50).1
  have h81 : EA B D C C D B := «lemma:ABCequalsCBA» B D C h80
  have h82 : AO B A C B D C := «lemma:angleorderrespectscongruence» B A C C D B B D C h79 h81
  have h83 : (TT B A A C B D D C) ∧ (AO B A C B D C) := ⟨h38, h82⟩
  exact h83

end Euclid
