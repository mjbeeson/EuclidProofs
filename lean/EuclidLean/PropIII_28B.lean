import EuclidLean.Basic
import EuclidLean.L_III_26C
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop10
import EuclidLean.PropIII_02
import EuclidLean.PropIII_28A

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.28B» (J G P Q M H B C K E F L : 𝕄) (h1 : CI J G P Q) (h2 : CI M H P Q) (h3 : ON B J) (h4 : ON C J) (h5 : ON K J) (h6 : ON E M) (h7 : ON F M) (h8 : ON L M) (h9 : EE B C E F) (h10 : SS G K B C) (h11 : SS H L E F) :
    ES B K C E L F := by
  obtain ⟨w, u, v, h12⟩ := id h10
  have h13 : NC B C G := h12.2.2.2.2.1
  have h14 : NE B C := («lemma:NCdistinct» B C G h13).1
  obtain ⟨N, h15⟩ := «proposition:10» B C h14
  have h16 : BE B N C := h15.1
  have h17 : IC N J := «proposition:III.02» J G P Q B C N h1 h3 h4 h16
  have h18 : B = B := «cn:equalityreflexive» B
  have h19 : CO B C B := Or.inr (Or.inl h18)
  have h20 : CO B N C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16))))
  have h21 : CO B C N := («lemma:collinearorder» B N C h20).2.2.2.1
  have h22 : NE B N := («lemma:betweennotequal» B N C h16).2.1
  have h23 : NC B N G := «lemma:NChelper» B C G B N h13 h19 h21 h22
  have h24 : NE N G := («lemma:NCdistinct» B N G h23).2.1
  have h25 : NE G N := «lemma:inequalitysymmetric» N G h24
  obtain ⟨I, V, h26⟩ := «postulate:line-circle» J G P Q N G h1 h17 h25
  have h27 : BE G N V := h26.2.1
  have h28 : ON V J := h26.2.2.2.1
  have h29 : OS G B C V := ⟨N, h27, h21, h13⟩
  obtain ⟨t, r, s, h30⟩ := id h11
  have h31 : NC E F H := h30.2.2.2.2.1
  have h32 : NE E F := («lemma:NCdistinct» E F H h31).1
  obtain ⟨S, h33⟩ := «proposition:10» E F h32
  have h34 : BE E S F := h33.1
  have h35 : IC S M := «proposition:III.02» M H P Q E F S h2 h6 h7 h34
  have h36 : E = E := «cn:equalityreflexive» E
  have h37 : CO E F E := Or.inr (Or.inl h36)
  have h38 : CO E S F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h34))))
  have h39 : CO E F S := («lemma:collinearorder» E S F h38).2.2.2.1
  have h40 : NE E S := («lemma:betweennotequal» E S F h34).2.1
  have h41 : NC E S H := «lemma:NChelper» E F H E S h31 h37 h39 h40
  have h42 : NE S H := («lemma:NCdistinct» E S H h41).2.1
  have h43 : NE H S := «lemma:inequalitysymmetric» S H h42
  obtain ⟨U, W, h44⟩ := «postulate:line-circle» M H P Q S H h2 h35 h43
  have h45 : BE H S W := h44.2.1
  have h46 : ON W M := h44.2.2.2.1
  have h47 : OS H E F W := ⟨S, h45, h39, h31⟩
  have h48 : ES B V C E W F := «proposition:III.28A» J G P Q M H B C V E F W h1 h2 h3 h4 h28 h6 h7 h46 h9 h29 h47
  have h49 : SS K G B C := («lemma:samesidesymmetric» G K B C h10).1
  have h50 : OS K B C V := «lemma:planeseparation» K G B C V h49 h29
  have h51 : SS L H E F := («lemma:samesidesymmetric» H L E F h11).1
  have h52 : OS L E F W := «lemma:planeseparation» L H E F W h51 h47
  have h53 : ES B K C E L F := «lemma:III.26C» J G P Q M H K B C V L E F W h1 h2 h5 h3 h4 h28 h8 h6 h7 h46 h50 h52 h48
  exact h53

end Euclid
