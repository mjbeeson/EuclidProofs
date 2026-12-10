import EuclidLean.Basic
import EuclidLean.L_III_02converse
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_RTsymmetric
import EuclidLean.L_centernotoncircle
import EuclidLean.L_supplements2
import EuclidLean.PropIII_02
import EuclidLean.PropIII_22

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.26C» (J G P Q M H A B C K D E F L : 𝕄) (h1 : CI J G P Q) (h2 : CI M H P Q) (h3 : ON A J) (h4 : ON B J) (h5 : ON C J) (h6 : ON K J) (h7 : ON D M) (h8 : ON E M) (h9 : ON F M) (h10 : ON L M) (h11 : OS A B C K) (h12 : OS D E F L) (h13 : ES B K C E L F) :
    ES B A C E D F := by
  obtain ⟨R, U, V, W, S, u, v, w, h14⟩ := id h13
  have h15 : EA B K C E L F := h14.2.2.2.2.2.2.2.2.2.2
  obtain ⟨X, h16⟩ := id h11
  have h17 : BE A X K := h16.1
  have h18 : CO B C X := h16.2.1
  have h19 : NC B C A := h16.2.2
  have h20 : IC X J := «proposition:III.02» J G P Q A K X h1 h3 h6 h17
  have h21 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h4
  have h22 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h4
  have h23 : NE P Q := «axiom:nocollapse» G B P Q h21 h22
  have h24 : NE B C := («lemma:NCdistinct» B C A h19).1
  have h25 : BE B X C := «lemma:III.02converse» J G P Q B C X h1 h23 h4 h5 h24 h18 h20
  have h26 : CR B C A K := ⟨X, h25, h17⟩
  have h27 : NC B A C := («lemma:NCorder» B C A h19).2.2.2.1
  have h28 : NE B A := («lemma:NCdistinct» B A C h27).1
  have h29 : NE A C := («lemma:NCdistinct» B A C h27).2.1
  have h30 : RT B A C B K C := «proposition:III.22» J G P Q B A C K h1 h4 h3 h5 h6 h26 h28 h29
  obtain ⟨Y, h31⟩ := id h12
  have h32 : BE D Y L := h31.1
  have h33 : CO E F Y := h31.2.1
  have h34 : NC E F D := h31.2.2
  have h35 : IC Y M := «proposition:III.02» M H P Q D L Y h2 h7 h10 h32
  have h36 : NE H E := «lemma:centernotoncircle» M H P Q E h2 h8
  have h37 : NE E F := («lemma:NCdistinct» E F D h34).1
  have h38 : BE E Y F := «lemma:III.02converse» M H P Q E F Y h2 h23 h8 h9 h37 h33 h35
  have h39 : CR E F D L := ⟨Y, h38, h32⟩
  have h40 : NC E D F := («lemma:NCorder» E F D h34).2.2.2.1
  have h41 : NE E D := («lemma:NCdistinct» E D F h40).1
  have h42 : NE D F := («lemma:NCdistinct» E D F h40).2.1
  have h43 : RT E D F E L F := «proposition:III.22» M H P Q E D F L h2 h8 h7 h9 h10 h39 h41 h42
  have h44 : RT B K C B A C := «lemma:RTsymmetric» B A C B K C h30
  have h45 : RT E L F E D F := «lemma:RTsymmetric» E D F E L F h43
  have h46 : EA B A C E D F := («lemma:supplements2» B K C B A C E L F E D F h44 h15 h45).1
  have h47 : EE B C E F := h14.2.2.2.2.2.2.2.2.2.1
  have h48 : EE P Q P Q := «cn:congruencereflexive» P Q
  have h49 : ES B A C E D F := ⟨J, G, P, Q, M, H, P, Q, h1, h4, h3, h5, h2, h8, h7, h9, h48, h47, h46⟩
  exact h49

end Euclid
