import EuclidLean.Basic
import EuclidLean.L_III_02converse
import EuclidLean.L_III_24A
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinearorder
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_supplements2
import EuclidLean.Prop10
import EuclidLean.PropIII_02
import EuclidLean.PropIII_22

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.24B» (J G P Q A B C K H R S D E F : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : CI K H R S) (h6 : ON D K) (h7 : ON E K) (h8 : ON F K) (h9 : EE A C D F) (h10 : EA A B C D E F) (h11 : OS G A C B) :
    EE P Q R S := by
  obtain ⟨T, h12⟩ := id h11
  have h13 : NC A C G := h12.2.2
  have h14 : NC D E F := «lemma:equalanglesNC» A B C D E F h10
  have h15 : EA D E F A B C := «lemma:equalanglessymmetric» A B C D E F h10
  have h16 : NC A B C := «lemma:equalanglesNC» D E F A B C h15
  have h17 : NE A B := («lemma:NCdistinct» A B C h16).1
  have h18 : NE B C := («lemma:NCdistinct» A B C h16).2.1
  have h19 : NE A C := («lemma:NCdistinct» A C G h13).1
  have h20 : NE D E := («lemma:NCdistinct» D E F h14).1
  have h21 : NE E F := («lemma:NCdistinct» D E F h14).2.1
  have h22 : NE D F := («lemma:NCdistinct» D E F h14).2.2.1
  have h23 : NE G A := «lemma:centernotoncircle» J G P Q A h1 h2
  have h24 : EE G A P Q := «axiom:circle-center-radius» J G P Q A h1 h2
  have h25 : NE P Q := «axiom:nocollapse» G A P Q h23 h24
  obtain ⟨N, h26⟩ := «proposition:10» A C h19
  have h27 : BE A N C := h26.1
  have h28 : IC N J := «proposition:III.02» J G P Q A C N h1 h2 h4 h27
  have h29 : A = A := «cn:equalityreflexive» A
  have h30 : CO A C A := Or.inr (Or.inl h29)
  have h31 : CO A N C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h27))))
  have h32 : CO A C N := («lemma:collinearorder» A N C h31).2.2.2.1
  have h33 : NE A N := («lemma:betweennotequal» A N C h27).2.1
  have h34 : NC A N G := «lemma:NChelper» A C G A N h13 h30 h32 h33
  have h35 : NE N G := («lemma:NCdistinct» A N G h34).2.1
  have h36 : NE G N := «lemma:inequalitysymmetric» N G h35
  obtain ⟨Z, h37⟩ := «lemma:extension» G N G N h36 h36
  have h38 : BE G N Z := h37.1
  have h39 : NE N Z := («lemma:betweennotequal» G N Z h38).1
  have h40 : NE Z N := «lemma:inequalitysymmetric» N Z h39
  obtain ⟨I, W, h41⟩ := «postulate:line-circle» J G P Q N Z h1 h28 h40
  have h42 : BE Z N W := h41.2.1
  have h43 : ON W J := h41.2.2.2.1
  have h44 : BE Z N G := «axiom:betweennesssymmetry» G N Z h38
  have h45 : RA N G W := ⟨Z, h42, h44⟩
  have h46 : SS G G A C := «lemma:samesidereflexive» A C G h13
  have h47 : SS G W A C := «lemma:sameside2» G G A C N W h46 h31 h45
  have h48 : SS W G A C := («lemma:samesidesymmetric» G W A C h47).1
  have h49 : OS W A C B := «lemma:planeseparation» W G A C B h48 h11
  obtain ⟨X, h50⟩ := id h49
  have h51 : BE W X B := h50.1
  have h52 : CO A C X := h50.2.1
  have h53 : IC X J := «proposition:III.02» J G P Q W B X h1 h43 h3 h51
  have h54 : BE A X C := «lemma:III.02converse» J G P Q A C X h1 h25 h2 h4 h19 h52 h53
  have h55 : BE B X W := «axiom:betweennesssymmetry» W X B h51
  have h56 : CR A C B W := ⟨X, h54, h55⟩
  have h57 : RT A B C A W C := «proposition:III.22» J G P Q A B C W h1 h2 h3 h4 h43 h56 h17 h18
  obtain ⟨M, h58⟩ := «proposition:10» D F h22
  have h59 : BE D M F := h58.1
  have h60 : IC M K := «proposition:III.02» K H R S D F M h5 h6 h8 h59
  have h61 : D = D := «cn:equalityreflexive» D
  have h62 : CO D F D := Or.inr (Or.inl h61)
  have h63 : CO D M F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h59))))
  have h64 : CO D F M := («lemma:collinearorder» D M F h63).2.2.2.1
  have h65 : NE D M := («lemma:betweennotequal» D M F h59).2.1
  have h66 : NC D F E := («lemma:NCorder» D E F h14).2.2.2.1
  have h67 : NC D M E := «lemma:NChelper» D F E D M h66 h62 h64 h65
  have h68 : NE M E := («lemma:NCdistinct» D M E h67).2.1
  have h69 : NE E M := «lemma:inequalitysymmetric» M E h68
  obtain ⟨y, V, h70⟩ := «postulate:line-circle» K H R S M E h5 h60 h69
  have h71 : BE E M V := h70.2.1
  have h72 : ON V K := h70.2.2.2.1
  have h73 : CR D F E V := ⟨M, h59, h71⟩
  have h74 : RT D E F D V F := «proposition:III.22» K H R S D E F V h5 h6 h7 h8 h72 h73 h20 h21
  have h75 : EA A W C D V F := («lemma:supplements2» A B C A W C D E F D V F h57 h10 h74).1
  have h76 : EE P Q R S := «lemma:III.24A» J G P Q A W C K H R S D V F h1 h2 h43 h4 h5 h6 h72 h8 h9 h75 h47
  exact h76

end Euclid
