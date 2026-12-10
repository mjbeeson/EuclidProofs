import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_PGrotate
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_planeseparation
import EuclidLean.L_samesidecollinear
import EuclidLean.L_samesideflip
import EuclidLean.Prop10
import EuclidLean.Prop23C
import EuclidLean.Prop42B
import EuclidLean.Prop44A

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:44» (a b c J D N A B R : 𝕄) (h1 : TR a b c) (h2 : NC J D N) (h3 : NC A B R) :
    ∃ X Y Z, (PG A B X Y) ∧ (EA A B X J D N) ∧ (EF a b Z c A B X Y) ∧ (MI b Z c) ∧ (OS X A B R) := by
  have h4 : NE A B := («lemma:NCdistinct» A B R h3).1
  have h5 : NC a b c := h1
  have h6 : NE b c := («lemma:NCdistinct» a b c h5).2.1
  obtain ⟨m, h7⟩ := «proposition:10» b c h6
  have h8 : BE b m c := h7.1
  have h9 : EE m b m c := h7.2
  have h10 : EE b m m c := («lemma:congruenceflip» m b m c h9).2.1
  have h11 : MI b m c := ⟨h8, h10⟩
  have h12 : NE m c := («lemma:betweennotequal» b m c h8).1
  obtain ⟨E, h13⟩ := «lemma:extension» A B m c h4 h12
  have h14 : BE A B E := h13.1
  have h15 : EE B E m c := h13.2
  have h16 : NE B E := («lemma:betweennotequal» A B E h14).1
  have h17 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
  have h18 : CO B A E := («lemma:collinearorder» A B E h17).1
  have h19 : B = B := «cn:equalityreflexive» B
  have h20 : CO B A B := Or.inr (Or.inl h19)
  have h21 : NC B A R := («lemma:NCorder» A B R h3).1
  have h22 : NC B E R := «lemma:NChelper» B A R B E h21 h20 h18 h16
  obtain ⟨g, e, h23⟩ := «proposition:23C» B E J D N R h16 h2 h22
  have h24 : NE B A := «lemma:inequalitysymmetric» A B h4
  obtain ⟨P, h25⟩ := «lemma:extension» B A B A h24 h24
  have h26 : NE B E := («lemma:betweennotequal» A B E h14).1
  have h27 : NE E B := «lemma:inequalitysymmetric» B E h26
  have h28 : NE b m := («lemma:betweennotequal» b m c h8).2.1
  obtain ⟨Q, h29⟩ := «lemma:extension» E B b m h27 h28
  have h30 : BE E B Q := h29.1
  have h31 : EE B Q b m := h29.2
  have h32 : EE b m m c := («lemma:congruenceflip» m b m c h9).2.1
  have h33 : EE B Q m c := «lemma:congruencetransitive» B Q b m m c h31 h32
  have h34 : EE m c B E := «lemma:congruencesymmetric» B E m c h15
  have h35 : EE B Q B E := «lemma:congruencetransitive» B Q m c B E h33 h34
  have h36 : BE Q B E := «axiom:betweennesssymmetry» E B Q h30
  have h37 : EE Q B B E := («lemma:congruenceflip» B Q B E h35).2.1
  have h38 : MI Q B E := ⟨h36, h37⟩
  have h39 : NC A B R := h3
  have h40 : NC B A R := («lemma:NCorder» A B R h39).1
  have h41 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
  have h42 : CO B A E := («lemma:collinearorder» A B E h41).1
  have h43 : NE B E := («lemma:betweennotequal» Q B E h36).1
  have h44 : NC B E R := «lemma:NChelper» B A R B E h40 h20 h42 h43
  have h45 : NC R B E := («lemma:NCorder» B E R h44).2.2.1
  obtain ⟨G, F, h46⟩ := «proposition:42B» a b c m J D N Q B E R h1 h11 h2 h38 h15 h45
  have h47 : PG G B E F := h46.1
  have h48 : PG B E F G := «lemma:PGrotate» G B E F h47
  have h49 : EF a b m c G B E F := h46.2.1
  have h50 : EA E B G J D N := h46.2.2.1
  have h51 : SS R G B E := h46.2.2.2
  obtain ⟨M, L, h52⟩ := «proposition:44A» B E F G J D N A h48 h50 h14
  have h53 : PG A B M L := h52.1
  have h54 : EA A B M J D N := h52.2.1
  have h55 : EF B E F G L M B A := h52.2.2.1
  have h56 : BE G B M := h52.2.2.2
  have h57 : B = B := «cn:equalityreflexive» B
  have h58 : CO A B B := Or.inr (Or.inr (Or.inl h57))
  have h59 : PR G B E F := h47.1
  have h60 : NC G B E := («lemma:parallelNC» G B E F h59).1
  have h61 : NC E B G := («lemma:NCorder» G B E h60).2.2.2.2
  have h62 : CO E B A := («lemma:collinearorder» B A E h42).2.2.1
  have h63 : B = B := «cn:equalityreflexive» B
  have h64 : CO E B B := Or.inr (Or.inr (Or.inl h63))
  have h65 : NC A B G := «lemma:NChelper» E B G A B h61 h62 h64 h4
  have h66 : OS G A B M := ⟨B, h56, h58, h65⟩
  have h67 : EF a b m c B E F G := («axiom:EFpermutation» a b m c G B E F h49).1
  have h68 : EF a b m c L M B A := «axiom:EFtransitive» a b m c B E F G L M B A h67 h55
  have h69 : EF a b m c A B M L := («axiom:EFpermutation» a b m c L M B A h68).2.1
  have h70 : CO B E A := («lemma:collinearorder» E B A h62).1
  have h71 : SS R G B A := «lemma:samesidecollinear» R G B E A h51 h70 h24
  have h72 : SS R G A B := «lemma:samesideflip» R G B A h71
  have h73 : OS R A B M := «lemma:planeseparation» R G A B M h72 h66
  have h74 : OS M A B R := «lemma:oppositesidesymmetric» R A B M h73
  have h75 : (PG A B M L) ∧ (EA A B M J D N) ∧ (EF a b m c A B M L) ∧ (MI b m c) ∧ (OS M A B R) := ⟨h53, h54, h69, h11, h74⟩
  exact ⟨M, L, m, h75⟩

end Euclid
