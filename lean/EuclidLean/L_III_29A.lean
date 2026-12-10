import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_inequalitysymmetric
import EuclidLean.Prop10
import EuclidLean.PropIII_02
import EuclidLean.PropIII_26B
import EuclidLean.PropIII_29

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.29A» (J G P Q A B C D E F : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : ON D J) (h6 : ON E J) (h7 : ON F J) (h8 : NC B C A) (h9 : NC E F D) (h10 : EA B A C E D F) :
    EE B C E F := by
  have h11 : NE B C := («lemma:NCdistinct» B C A h8).1
  obtain ⟨m, h12⟩ := «proposition:10» B C h11
  have h13 : BE B m C := h12.1
  have h14 : IC m J := «proposition:III.02» J G P Q B C m h1 h3 h4 h13
  have h15 : B = B := «cn:equalityreflexive» B
  have h16 : CO B C B := Or.inr (Or.inl h15)
  have h17 : CO B m C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))
  have h18 : CO B C m := («lemma:collinearorder» B m C h17).2.2.2.1
  have h19 : NE B m := («lemma:betweennotequal» B m C h13).2.1
  have h20 : NC B m A := «lemma:NChelper» B C A B m h8 h16 h18 h19
  have h21 : NE m A := («lemma:NCdistinct» B m A h20).2.1
  have h22 : NE A m := «lemma:inequalitysymmetric» m A h21
  obtain ⟨x, K, h23⟩ := «postulate:line-circle» J G P Q m A h1 h14 h22
  have h24 : BE A m K := h23.2.1
  have h25 : ON K J := h23.2.2.2.1
  have h26 : OS A B C K := ⟨m, h24, h18, h8⟩
  have h27 : NE E F := («lemma:NCdistinct» E F D h9).1
  obtain ⟨n, h28⟩ := «proposition:10» E F h27
  have h29 : BE E n F := h28.1
  have h30 : IC n J := «proposition:III.02» J G P Q E F n h1 h6 h7 h29
  have h31 : E = E := «cn:equalityreflexive» E
  have h32 : CO E F E := Or.inr (Or.inl h31)
  have h33 : CO E n F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h29))))
  have h34 : CO E F n := («lemma:collinearorder» E n F h33).2.2.2.1
  have h35 : NE E n := («lemma:betweennotequal» E n F h29).2.1
  have h36 : NC E n D := «lemma:NChelper» E F D E n h9 h32 h34 h35
  have h37 : NE n D := («lemma:NCdistinct» E n D h36).2.1
  have h38 : NE D n := «lemma:inequalitysymmetric» n D h37
  obtain ⟨y, L, h39⟩ := «postulate:line-circle» J G P Q n D h1 h30 h38
  have h40 : BE D n L := h39.2.1
  have h41 : ON L J := h39.2.2.2.1
  have h42 : OS D E F L := ⟨n, h40, h34, h9⟩
  have h43 : ES B K C E L F := «proposition:III.26B» J G P Q J G A B C K D E F L h1 h1 h2 h3 h4 h25 h5 h6 h7 h41 h26 h42 h10
  have h44 : EE B C E F := «proposition:III.29» J G P Q J G B C K E F L h1 h1 h3 h4 h25 h6 h7 h41 h43
  exact h44

end Euclid
