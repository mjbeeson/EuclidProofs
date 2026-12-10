import EuclidAuto.Basic
import EuclidAuto.L_PGrotate
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearparallel2
import EuclidAuto.L_diagonalsmeet
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_parallelNC
import EuclidAuto.L_triangletoparallelogram
import EuclidAuto.Prop34
import EuclidAuto.Prop36
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:38» (P Q B C A D E F : 𝕄) (h1 : PR P Q B C) (h2 : CO P Q A) (h3 : CO P Q D) (h4 : EE B C E F) (h5 : CO B C E) (h6 : CO B C F) :
    ET A B C D E F := by
  obtain ⟨G, h9⟩ := «lemma:triangletoparallelogram» C B P Q A (by bk) h2
  have h12 : PG G B C A := «lemma:PGrotate» A G B C (by bk)
  have h13 : NC P B C := («lemma:parallelNC» P Q B C h1).2.1
  have h15 : NE E F := «axiom:nocollapse» B C E F (by bk) h4
  have h16 : PR P Q E F := «lemma:collinearparallel2» P Q B C E F h1 h5 h6 h15
  obtain ⟨H, h18⟩ := «lemma:triangletoparallelogram» E F P Q D (by bk) h3
  have h21 : PG H F E D := «lemma:PGrotate» D H F E (by bk)
  have h23 : NC P Q B := («lemma:parallelNC» P Q B C h1).1
  have h25 : CO G A H := «lemma:collinear5» P Q G A H (by bk) (by bk) h2 (by bk)
  have h26 : CO G A D := «lemma:collinear5» P Q G A D (by bk) (by bk) h2 h3
  have h29 : EF G B C A H F E D := «proposition:36» G B C A H F E D h12 h21 h25 h26 (by bk) (by bk) (by bk)
  have h30 : EF G B C A E F H D := («axiom:EFpermutation» G B C A H F E D h29).2.2.2.2.2.1
  have h31 : EF E F H D G B C A := «axiom:EFsymmetric» G B C A E F H D h30
  have h32 : EF E F H D C B G A := («axiom:EFpermutation» E F H D G B C A h31).2.2.2.2.2.1
  obtain ⟨M, h33⟩ := «lemma:diagonalsmeet» D H F E (by bk)
  have h36 : CO D M F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D M F by bk)))))
  obtain ⟨m, h38⟩ := «lemma:diagonalsmeet» A G B C (by bk)
  have h41 : CO A m B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A m B by bk)))))
  have h43 : PR A G B C := (show PG A G B C by bk).1
  have h44 : NC A G B := («lemma:parallelNC» A G B C h43).1
  have h46 : PR D H F E := (show PG D H F E by bk).1
  have h47 : NC D H F := («lemma:parallelNC» D H F E h46).1
  have h49 : OS G B A C := ⟨m, (show BE G m C by bk), (show CO B A m by bk), (show NC B A G by bk)⟩
  have h50 : OS C B A G := «lemma:oppositesidesymmetric» G B A C h49
  have h51 : OS H F D E := ⟨M, (show BE H M E by bk), (show CO F D M by bk), (show NC F D H by bk)⟩
  have h52 : OS E F D H := «lemma:oppositesidesymmetric» H F D E h51
  have h54 : TC F H D D E F := («proposition:34» H F E D (by bk)).2.2.2.2
  have h55 : ET F H D D E F := «axiom:congruentequal» F H D D E F h54
  have h56 : ET F H D E F D := («axiom:ETpermutation» F H D D E F h55).1
  have h57 : ET E F D F H D := «axiom:ETsymmetric» F H D E F D h56
  have h58 : ET E F D F D H := («axiom:ETpermutation» E F D F H D h57).2.1
  have h59 : PG G B C A := «lemma:PGrotate» A G B C (by bk)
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
