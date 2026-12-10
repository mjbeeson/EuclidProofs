import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_PGrotate
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel2
import EuclidLean.L_congruenceflip
import EuclidLean.L_diagonalsmeet
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_triangletoparallelogram
import EuclidLean.Prop34
import EuclidLean.Prop36

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:38» (P Q B C A D E F : 𝕄) (h1 : PR P Q B C) (h2 : CO P Q A) (h3 : CO P Q D) (h4 : EE B C E F) (h5 : CO B C E) (h6 : CO B C F) :
    ET A B C D E F := by
  have h7 : PR B C P Q := «lemma:parallelsymmetric» P Q B C h1
  have h8 : PR C B P Q := («lemma:parallelflip» B C P Q h7).1
  obtain ⟨G, h9⟩ := «lemma:triangletoparallelogram» C B P Q A h8 h2
  have h10 : PG A G B C := h9.1
  have h11 : CO P Q G := h9.2
  have h12 : PG G B C A := «lemma:PGrotate» A G B C h10
  have h13 : NC P B C := («lemma:parallelNC» P Q B C h1).2.1
  have h14 : NE B C := («lemma:NCdistinct» P B C h13).2.1
  have h15 : NE E F := «axiom:nocollapse» B C E F h14 h4
  have h16 : PR P Q E F := «lemma:collinearparallel2» P Q B C E F h1 h5 h6 h15
  have h17 : PR E F P Q := «lemma:parallelsymmetric» P Q E F h16
  obtain ⟨H, h18⟩ := «lemma:triangletoparallelogram» E F P Q D h17 h3
  have h19 : PG D H F E := h18.1
  have h20 : CO P Q H := h18.2
  have h21 : PG H F E D := «lemma:PGrotate» D H F E h19
  have h22 : EE B C F E := («lemma:congruenceflip» B C E F h4).2.2
  have h23 : NC P Q B := («lemma:parallelNC» P Q B C h1).1
  have h24 : NE P Q := («lemma:NCdistinct» P Q B h23).1
  have h25 : CO G A H := «lemma:collinear5» P Q G A H h24 h11 h2 h20
  have h26 : CO G A D := «lemma:collinear5» P Q G A D h24 h11 h2 h3
  have h27 : CO B C F := h6
  have h28 : CO B C E := h5
  have h29 : EF G B C A H F E D := «proposition:36» G B C A H F E D h12 h21 h25 h26 h27 h28 h22
  have h30 : EF G B C A E F H D := («axiom:EFpermutation» G B C A H F E D h29).2.2.2.2.2.1
  have h31 : EF E F H D G B C A := «axiom:EFsymmetric» G B C A E F H D h30
  have h32 : EF E F H D C B G A := («axiom:EFpermutation» E F H D G B C A h31).2.2.2.2.2.1
  obtain ⟨M, h33⟩ := «lemma:diagonalsmeet» D H F E h19
  have h34 : BE D M F := h33.1
  have h35 : BE H M E := h33.2
  have h36 : CO D M F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h34))))
  have h37 : CO F D M := («lemma:collinearorder» D M F h36).2.2.1
  obtain ⟨m, h38⟩ := «lemma:diagonalsmeet» A G B C h10
  have h39 : BE A m B := h38.1
  have h40 : BE G m C := h38.2
  have h41 : CO A m B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h39))))
  have h42 : CO B A m := («lemma:collinearorder» A m B h41).2.2.1
  have h43 : PR A G B C := h10.1
  have h44 : NC A G B := («lemma:parallelNC» A G B C h43).1
  have h45 : NC B A G := («lemma:NCorder» A G B h44).2.2.1
  have h46 : PR D H F E := h19.1
  have h47 : NC D H F := («lemma:parallelNC» D H F E h46).1
  have h48 : NC F D H := («lemma:NCorder» D H F h47).2.2.1
  have h49 : OS G B A C := ⟨m, h40, h42, h45⟩
  have h50 : OS C B A G := «lemma:oppositesidesymmetric» G B A C h49
  have h51 : OS H F D E := ⟨M, h35, h37, h48⟩
  have h52 : OS E F D H := «lemma:oppositesidesymmetric» H F D E h51
  have h53 : PG H F E D := h21
  have h54 : TC F H D D E F := («proposition:34» H F E D h53).2.2.2.2
  have h55 : ET F H D D E F := «axiom:congruentequal» F H D D E F h54
  have h56 : ET F H D E F D := («axiom:ETpermutation» F H D D E F h55).1
  have h57 : ET E F D F H D := «axiom:ETsymmetric» F H D E F D h56
  have h58 : ET E F D F D H := («axiom:ETpermutation» E F D F H D h57).2.1
  have h59 : PG G B C A := «lemma:PGrotate» A G B C h10
  have h60 : TC B G A A C B := («proposition:34» G B C A h59).2.2.2.2
  have h61 : ET B G A A C B := «axiom:congruentequal» B G A A C B h60
  have h62 : ET B G A C B A := («axiom:ETpermutation» B G A A C B h61).1
  have h63 : ET C B A B G A := «axiom:ETsymmetric» B G A C B A h62
  have h64 : ET C B A B A G := («axiom:ETpermutation» C B A B G A h63).2.1
  have h65 : ET E F D C B A := «axiom:halvesofequals» E F D H C B A G h58 h52 h64 h50 h32
  have h66 : ET E F D A B C := («axiom:ETpermutation» E F D C B A h65).2.2.2.1
  have h67 : ET A B C E F D := «axiom:ETsymmetric» E F D A B C h66
  have h68 : ET A B C D E F := («axiom:ETpermutation» A B C E F D h67).2.2.2.2
  exact h68

end Euclid
