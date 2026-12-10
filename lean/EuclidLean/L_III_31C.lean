import EuclidLean.Basic
import EuclidLean.L_III_02converse
import EuclidLean.L_III_31B
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_RTsymmetric
import EuclidLean.L_acuteplusright
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinearorder
import EuclidLean.L_extension
import EuclidLean.L_fivehelper
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop10
import EuclidLean.PropIII_02
import EuclidLean.PropIII_22

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.31C» (J G P Q A B C : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : OS G B C A) :
    ∃ X Y Z, (RR X Y Z) ∧ (AO X Y Z B A C) := by
  obtain ⟨u, h6⟩ := id h5
  have h7 : NC B C G := h6.2.2
  have h8 : NE B C := («lemma:NCdistinct» B C G h7).1
  obtain ⟨N, h9⟩ := «proposition:10» B C h8
  have h10 : BE B N C := h9.1
  have h11 : IC N J := «proposition:III.02» J G P Q B C N h1 h3 h4 h10
  have h12 : B = B := «cn:equalityreflexive» B
  have h13 : CO B C B := Or.inr (Or.inl h12)
  have h14 : CO B N C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
  have h15 : CO B C N := («lemma:collinearorder» B N C h14).2.2.2.1
  have h16 : NE B N := («lemma:betweennotequal» B N C h10).2.1
  have h17 : NC B N G := «lemma:NChelper» B C G B N h7 h13 h15 h16
  have h18 : NE N G := («lemma:NCdistinct» B N G h17).2.1
  have h19 : NE G N := «lemma:inequalitysymmetric» N G h18
  obtain ⟨T, h20⟩ := «lemma:extension» G N G N h19 h19
  have h21 : BE G N T := h20.1
  have h22 : NE N T := («lemma:betweennotequal» G N T h21).1
  have h23 : NE T N := «lemma:inequalitysymmetric» N T h22
  obtain ⟨I, V, h24⟩ := «postulate:line-circle» J G P Q N T h1 h11 h23
  have h25 : BE T N V := h24.2.1
  have h26 : ON V J := h24.2.2.2.1
  have h27 : BE T N G := «axiom:betweennesssymmetry» G N T h21
  have h28 : RA N G V := ⟨T, h25, h27⟩
  have h29 : SS G G B C := «lemma:samesidereflexive» B C G h7
  have h30 : SS G V B C := «lemma:sameside2» G G B C N V h29 h14 h28
  have h31 : SS V G B C := («lemma:samesidesymmetric» G V B C h30).1
  have h32 : OS V B C A := «lemma:planeseparation» V G B C A h31 h5
  have h33 : OS A B C V := «lemma:oppositesidesymmetric» V B C A h32
  obtain ⟨R, h34⟩ := id h33
  have h35 : BE A R V := h34.1
  have h36 : CO B C R := h34.2.1
  have h37 : NC B C A := h34.2.2
  have h38 : IC R J := «proposition:III.02» J G P Q A V R h1 h2 h26 h35
  have h39 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h3
  have h40 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h3
  have h41 : NE P Q := «axiom:nocollapse» G B P Q h39 h40
  have h42 : BE B R C := «lemma:III.02converse» J G P Q B C R h1 h41 h3 h4 h8 h36 h38
  have h43 : CR B C A V := ⟨R, h42, h35⟩
  have h44 : NC B A C := («lemma:NCorder» B C A h37).2.2.2.1
  have h45 : NE B A := («lemma:NCdistinct» B A C h44).1
  have h46 : NE A C := («lemma:NCdistinct» B A C h44).2.1
  have h47 : RT B A C B V C := «proposition:III.22» J G P Q B A C V h1 h3 h2 h4 h26 h43 h45 h46
  have h48 : AC B V C := «lemma:III.31B» J G P Q V B C h1 h26 h3 h4 h30
  obtain ⟨X, Y, Z, h49⟩ := id h48
  have h50 : RR X Y Z := h49.1
  have h51 : AO B V C X Y Z := h49.2
  obtain ⟨e, f, h, h52⟩ := «lemma:acuteplusright» B V C X Y Z h48 h50
  have h53 : RT B V C B A C := «lemma:RTsymmetric» B A C B V C h47
  have h54 : AO X Y Z B A C := «lemma:fivehelper» B V C X Y Z e f h B A C h52 h53
  have h55 : (RR X Y Z) ∧ (AO X Y Z B A C) := ⟨h50, h54⟩
  exact ⟨X, Y, Z, h55⟩

end Euclid
