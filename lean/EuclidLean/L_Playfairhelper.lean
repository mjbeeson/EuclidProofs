import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_parallelNC
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidetransitive
import EuclidLean.Prop04
import EuclidLean.Prop07
import EuclidLean.Prop29B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:Playfairhelper» (A B C D E : 𝕄) (h1 : PR A B C D) (h2 : PR A B C E) (h3 : CR A D B C) (h4 : CR A E B C) :
    CO C D E := by
  obtain ⟨M, h5⟩ := id h3
  obtain ⟨m, h6⟩ := id h4
  have h7 : BE A M D := h5.1
  have h8 : BE B M C := h5.2
  have h9 : BE A m E := h6.1
  have h10 : BE B m C := h6.2
  have h11 : NE B C := («lemma:betweennotequal» B m C h10).2.2
  have h12 : BE E m A := «axiom:betweennesssymmetry» A m E h9
  have h13 : BE D M A := «axiom:betweennesssymmetry» A M D h7
  have h14 : CO B M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
  have h15 : CO B m C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
  have h16 : CO C B M := («lemma:collinearorder» B M C h14).2.2.1
  have h17 : CO C B m := («lemma:collinearorder» B m C h15).2.2.1
  have h18 : NC B C E := («lemma:parallelNC» A B C E h2).2.2.1
  have h19 : NC C B E := («lemma:NCorder» B C E h18).1
  have h20 : NC B C D := («lemma:parallelNC» A B C D h1).2.2.1
  have h21 : NC C B D := («lemma:NCorder» B C D h20).1
  have h22 : OS E C B A := ⟨m, h12, h17, h19⟩
  have h23 : OS D C B A := ⟨M, h13, h16, h21⟩
  have h24 : PR C D A B := «lemma:parallelsymmetric» A B C D h1
  have h25 : PR C E A B := «lemma:parallelsymmetric» A B C E h2
  have h26 : PR E C B A := («lemma:parallelflip» C E A B h25).2.2
  have h27 : PR D C B A := («lemma:parallelflip» C D A B h24).2.2
  have h28 : EA E C B C B A := «proposition:29B» E C B A h26 h22
  have h29 : EA D C B C B A := «proposition:29B» D C B A h27 h23
  have h30 : EA C B A D C B := «lemma:equalanglessymmetric» D C B C B A h29
  have h31 : EA E C B D C B := «lemma:equalanglestransitive» E C B C B A D C B h28 h30
  have h32 : NE C E := («lemma:NCdistinct» B C E h18).2.1
  have h33 : NE C D := («lemma:NCdistinct» B C D h20).2.1
  obtain ⟨e, h34⟩ := «lemma:layoff» C E C D h32 h33
  have h35 : RA C E e := h34.1
  have h36 : EE C e C D := h34.2
  have h37 : B = B := «cn:equalityreflexive» B
  have h38 : NE C B := «lemma:inequalitysymmetric» B C h11
  have h39 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl h37)) h38
  have h40 : EE C B C B := «cn:congruencereflexive» C B
  have h41 : NC E C B := («lemma:NCorder» C B E h19).2.2.1
  have h42 : EA E C B E C B := «lemma:equalanglesreflexive» E C B h41
  have h43 : EA E C B e C B := «lemma:equalangleshelper» E C B E C B e B h42 h35 h39
  have h44 : EA e C B E C B := «lemma:equalanglessymmetric» E C B e C B h43
  have h45 : EA e C B D C B := «lemma:equalanglestransitive» e C B E C B D C B h44 h31
  have h46 : CO C E e := «lemma:rayimpliescollinear» C E e h35
  have h47 : C = C := «cn:equalityreflexive» C
  have h48 : CO C E C := Or.inr (Or.inl h47)
  have h49 : NC C E B := («lemma:NCorder» E C B h41).1
  have h50 : NE C e := «lemma:raystrict» C E e h35
  have h51 : NC C e B := «lemma:NChelper» C E B C e h49 h48 h46 h50
  have h52 : NC e C B := («lemma:NCorder» C e B h51).1
  have h53 : EE e B D B := («proposition:04» C e C D B B h36 h40 h45).1
  have h54 : NC B C E := («lemma:parallelNC» A B C E h2).2.2.1
  have h55 : NC C B E := («lemma:NCorder» B C E h54).1
  have h56 : NC B C D := («lemma:parallelNC» A B C D h1).2.2.1
  have h57 : NC C B D := («lemma:NCorder» B C D h56).1
  have h58 : (CO C B m) ∧ (CO C B M) ∧ (BE E m A) ∧ (BE D M A) ∧ (NC C B E) ∧ (NC C B E) := ⟨h17, h16, h12, h13, h19, h19⟩
  have h59 : SS E D C B := ⟨A, m, M, h17, h16, h12, h13, h55, h57⟩
  have h60 : NC C B e := («lemma:NCorder» e C B h52).2.1
  have h61 : CO C C B := Or.inl h47
  have h62 : RA C e E := «lemma:ray5» C E e h35
  have h63 : SS e e C B := «lemma:samesidereflexive» C B e h60
  have h64 : SS e E C B := «lemma:sameside2» e e C B C E h63 h61 h62
  have h65 : SS e D C B := «lemma:samesidetransitive» e E C B D h64 h59
  have h66 : EE e C D C := («lemma:congruenceflip» C e C D h36).1
  have h67 : EE e B D B := h53
  have h68 : e = D := «proposition:07» C B e D h38 h66 h67 h65
  have h69 : CO C E D := by subst h68; exact h46
  have h70 : CO C D E := («lemma:collinearorder» C E D h69).2.2.2.1
  exact h70

end Euclid
