import EuclidAuto.Basic
import EuclidAuto.L_Euclid4
import EuclidAuto.L_crossimpliesopposite
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equaltorightisright
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_parallelNC
import EuclidAuto.L_ray4
import EuclidAuto.L_squareparallelogram
import EuclidAuto.L_squarerectangle
import EuclidAuto.L_trichotomy1
import EuclidAuto.Prop04
import EuclidAuto.Prop34
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:48A» (A B C D a b c d : 𝕄) (h1 : SQ A B C D) (h2 : SQ a b c d) (h3 : EF A B C D a b c d) :
    EE A B a b := by
  have h4 : PG A B C D := «lemma:squareparallelogram» A B C D h1
  have h5 : PG a b c d := «lemma:squareparallelogram» a b c d h2
  have h6 : TC B A D D C B := («proposition:34» A B C D h4).2.2.2.2
  have h7 : TC b a d d c b := («proposition:34» a b c d h5).2.2.2.2
  have h8 : ET B A D D C B := «axiom:congruentequal» B A D D C B h6
  have h9 : ET b a d d c b := «axiom:congruentequal» b a d d c b h7
  have h10 : ET B A D B D C := («axiom:ETpermutation» B A D D C B h8).2.2.2.2
  have h11 : ET B D C B A D := «axiom:ETsymmetric» B A D B D C h10
  have h12 : ET B D C A B D := («axiom:ETpermutation» B D C B A D h11).2.2.1
  have h13 : ET A B D B D C := «axiom:ETsymmetric» B D C A B D h12
  have h14 : ET b a d b d c := («axiom:ETpermutation» b a d d c b h9).2.2.2.2
  have h15 : ET b d c b a d := «axiom:ETsymmetric» b a d b d c h14
  have h16 : ET b d c a b d := («axiom:ETpermutation» b d c b a d h15).2.2.1
  have h17 : ET a b d b d c := «axiom:ETsymmetric» b d c a b d h16
  have h18 : RE A B C D := «lemma:squarerectangle» A B C D h1
  have h19 : RE a b c d := «lemma:squarerectangle» a b c d h2
  have h20 : CR A C B D := h18.2.2.2.2
  have h21 : CR a c b d := h19.2.2.2.2
  have h22 : PR A B C D := h4.1
  have h23 : NC A B D := («lemma:parallelNC» A B C D h22).2.2.2
  have h24 : PR a b c d := h5.1
  have h25 : NC a b d := («lemma:parallelNC» a b c d h24).2.2.2
  have h26 : OS A B D C := («lemma:crossimpliesopposite» A C B D h20 h23).1
  have h27 : OS a b d c := («lemma:crossimpliesopposite» a c b d h21 h25).1
  have h28 : ET A B D a b d := «axiom:halvesofequals» A B D C a b d c h13 h26 h17 h27 h3
  have h29 : EE a b d a := h2.2.2.1
  have h30 : EE A B D A := h1.2.2.1
  have h70 : ¬(LT a b A B) := by
    intro h33
    obtain ⟨E, h34⟩ := id h33
    have h37 : LT a d A B := «lemma:lessthancongruence2» a b A B a d h33 (by bk)
    have h38 : LT a d A D := «lemma:lessthancongruence» a d A B A D h37 (by bk)
    obtain ⟨F, h39⟩ := id h38
    have h42 : RR D A B := h1.2.2.2.1
    have h43 : RR d a b := h2.2.2.2.1
    have h46 : RA A D F := «lemma:ray4» A F D (Or.inl (show BE A F D by bk)) (by bk)
    have h47 : RA A B E := «lemma:ray4» A E B (Or.inl (show BE A E B by bk)) (by bk)
    have h50 : EA D A B F A E := «lemma:equalangleshelper» D A B D A B F E (by bk) h46 h47
    have h52 : RR F A E := «lemma:equaltorightisright» D A B F A E h42 (by bk)
    have h53 : EA F A E d a b := «lemma:Euclid4» F A E d a b h52 h43
    have h54 : EE F E d b := («proposition:04» A F a d E b (by bk) (by bk) h53).1
    have h57 : NC F A E := «lemma:equalanglesNC» D A B F A E h50
    have h58 : TR F A E := h57
    have h59 : TC F A E d a b := ⟨(show EE F A d a by bk), (show EE A E a b by bk), h54, h58⟩
    have h60 : ET F A E d a b := «axiom:congruentequal» F A E d a b h59
    have h61 : ET F A E a b d := («axiom:ETpermutation» F A E d a b h60).1
    have h62 : ET a b d A B D := «axiom:ETsymmetric» A B D a b d h28
    have h63 : ET F A E A B D := «axiom:ETtransitive» F A E a b d A B D h61 h62
    have h64 : ET F A E D A B := («axiom:ETpermutation» F A E A B D h63).2.2.2.2
    have h65 : ET D A B F A E := «axiom:ETsymmetric» F A E D A B h64
    have h66 : TR D A B := (show NC D A B by bk)
    have h69 : ¬(ET D A B F A E) := «axiom:deZolt2» D A B F E h66 (by bk) (by bk)
    exact h69 h65
  have h107 : ¬(LT A B a b) := by
    intro h71
    obtain ⟨e, h72⟩ := id h71
    have h75 : LT A D a b := «lemma:lessthancongruence2» A B a b A D h71 (by bk)
    have h76 : LT A D a d := «lemma:lessthancongruence» A D a b a d h75 (by bk)
    obtain ⟨f, h77⟩ := id h76
    have h80 : RR d a b := h2.2.2.2.1
    have h81 : RR D A B := h1.2.2.2.1
    have h84 : RA a d f := «lemma:ray4» a f d (Or.inl (show BE a f d by bk)) (by bk)
    have h85 : RA a b e := «lemma:ray4» a e b (Or.inl (show BE a e b by bk)) (by bk)
    have h88 : EA d a b f a e := «lemma:equalangleshelper» d a b d a b f e (by bk) h84 h85
    have h90 : RR f a e := «lemma:equaltorightisright» d a b f a e h80 (by bk)
    have h91 : EA f a e D A B := «lemma:Euclid4» f a e D A B h90 h81
    have h92 : EE f e D B := («proposition:04» a f A D e B (by bk) (by bk) h91).1
    have h95 : NC f a e := «lemma:equalanglesNC» d a b f a e h88
    have h96 : TR f a e := h95
    have h97 : TC f a e D A B := ⟨(show EE f a D A by bk), (show EE a e A B by bk), h92, h96⟩
    have h98 : ET f a e D A B := «axiom:congruentequal» f a e D A B h97
    have h99 : ET f a e A B D := («axiom:ETpermutation» f a e D A B h98).1
    have h100 : ET f a e a b d := «axiom:ETtransitive» f a e A B D a b d h99 h28
    have h101 : ET f a e d a b := («axiom:ETpermutation» f a e a b d h100).2.2.2.2
    have h102 : ET d a b f a e := «axiom:ETsymmetric» f a e d a b h101
    have h103 : TR d a b := (show NC d a b by bk)
    have h106 : ¬(ET d a b f a e) := «axiom:deZolt2» d a b f e h103 (by bk) (by bk)
    exact h106 h102
  have h110 : EE A B a b := «lemma:trichotomy1» A B a b h107 h70 (by bk) (by bk)
  exact h110

end Euclid
