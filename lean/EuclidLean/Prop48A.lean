import EuclidLean.Basic
import EuclidLean.L_Euclid4
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruenceflip
import EuclidLean.L_crossimpliesopposite
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equaltorightisright
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_parallelNC
import EuclidLean.L_ray4
import EuclidLean.L_squareparallelogram
import EuclidLean.L_squarerectangle
import EuclidLean.L_trichotomy1
import EuclidLean.Prop04
import EuclidLean.Prop34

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
  have h31 : EE a b a d := («lemma:congruenceflip» a b d a h29).2.2
  have h32 : EE A B A D := («lemma:congruenceflip» A B D A h30).2.2
  have h70 : ¬(LT a b A B) := by
    intro h33
    obtain ⟨E, h34⟩ := id h33
    have h35 : BE A E B := h34.1
    have h36 : EE A E a b := h34.2
    have h37 : LT a d A B := «lemma:lessthancongruence2» a b A B a d h33 h31
    have h38 : LT a d A D := «lemma:lessthancongruence» a d A B A D h37 h32
    obtain ⟨F, h39⟩ := id h38
    have h40 : BE A F D := h39.1
    have h41 : EE A F a d := h39.2
    have h42 : RR D A B := h1.2.2.2.1
    have h43 : RR d a b := h2.2.2.2.1
    have h44 : NE A D := («lemma:betweennotequal» A F D h40).2.2
    have h45 : NE A B := («lemma:betweennotequal» A E B h35).2.2
    have h46 : RA A D F := «lemma:ray4» A F D (Or.inl h40) h44
    have h47 : RA A B E := «lemma:ray4» A E B (Or.inl h35) h45
    have h48 : NC D A B := («lemma:NCorder» A B D h23).2.2.1
    have h49 : EA D A B D A B := «lemma:equalanglesreflexive» D A B h48
    have h50 : EA D A B F A E := «lemma:equalangleshelper» D A B D A B F E h49 h46 h47
    have h51 : EA F A E D A B := «lemma:equalanglessymmetric» D A B F A E h50
    have h52 : RR F A E := «lemma:equaltorightisright» D A B F A E h42 h51
    have h53 : EA F A E d a b := «lemma:Euclid4» F A E d a b h52 h43
    have h54 : EE F E d b := («proposition:04» A F a d E b h41 h36 h53).1
    have h55 : EE F A d a := («lemma:congruenceflip» A F a d h41).1
    have h56 : EE A E a b := h34.2
    have h57 : NC F A E := «lemma:equalanglesNC» D A B F A E h50
    have h58 : TR F A E := h57
    have h59 : TC F A E d a b := ⟨h55, h56, h54, h58⟩
    have h60 : ET F A E d a b := «axiom:congruentequal» F A E d a b h59
    have h61 : ET F A E a b d := («axiom:ETpermutation» F A E d a b h60).1
    have h62 : ET a b d A B D := «axiom:ETsymmetric» A B D a b d h28
    have h63 : ET F A E A B D := «axiom:ETtransitive» F A E a b d A B D h61 h62
    have h64 : ET F A E D A B := («axiom:ETpermutation» F A E A B D h63).2.2.2.2
    have h65 : ET D A B F A E := «axiom:ETsymmetric» F A E D A B h64
    have h66 : TR D A B := h48
    have h67 : BE A F D := h39.1
    have h68 : BE A E B := h34.1
    have h69 : ¬(ET D A B F A E) := «axiom:deZolt2» D A B F E h66 h67 h68
    exact h69 h65
  have h107 : ¬(LT A B a b) := by
    intro h71
    obtain ⟨e, h72⟩ := id h71
    have h73 : BE a e b := h72.1
    have h74 : EE a e A B := h72.2
    have h75 : LT A D a b := «lemma:lessthancongruence2» A B a b A D h71 h32
    have h76 : LT A D a d := «lemma:lessthancongruence» A D a b a d h75 h31
    obtain ⟨f, h77⟩ := id h76
    have h78 : BE a f d := h77.1
    have h79 : EE a f A D := h77.2
    have h80 : RR d a b := h2.2.2.2.1
    have h81 : RR D A B := h1.2.2.2.1
    have h82 : NE a d := («lemma:betweennotequal» a f d h78).2.2
    have h83 : NE a b := («lemma:betweennotequal» a e b h73).2.2
    have h84 : RA a d f := «lemma:ray4» a f d (Or.inl h78) h82
    have h85 : RA a b e := «lemma:ray4» a e b (Or.inl h73) h83
    have h86 : NC d a b := («lemma:NCorder» a b d h25).2.2.1
    have h87 : EA d a b d a b := «lemma:equalanglesreflexive» d a b h86
    have h88 : EA d a b f a e := «lemma:equalangleshelper» d a b d a b f e h87 h84 h85
    have h89 : EA f a e d a b := «lemma:equalanglessymmetric» d a b f a e h88
    have h90 : RR f a e := «lemma:equaltorightisright» d a b f a e h80 h89
    have h91 : EA f a e D A B := «lemma:Euclid4» f a e D A B h90 h81
    have h92 : EE f e D B := («proposition:04» a f A D e B h79 h74 h91).1
    have h93 : EE f a D A := («lemma:congruenceflip» a f A D h79).1
    have h94 : EE a e A B := h72.2
    have h95 : NC f a e := «lemma:equalanglesNC» d a b f a e h88
    have h96 : TR f a e := h95
    have h97 : TC f a e D A B := ⟨h93, h94, h92, h96⟩
    have h98 : ET f a e D A B := «axiom:congruentequal» f a e D A B h97
    have h99 : ET f a e A B D := («axiom:ETpermutation» f a e D A B h98).1
    have h100 : ET f a e a b d := «axiom:ETtransitive» f a e A B D a b d h99 h28
    have h101 : ET f a e d a b := («axiom:ETpermutation» f a e a b d h100).2.2.2.2
    have h102 : ET d a b f a e := «axiom:ETsymmetric» f a e d a b h101
    have h103 : TR d a b := h86
    have h104 : BE a f d := h77.1
    have h105 : BE a e b := h72.1
    have h106 : ¬(ET d a b f a e) := «axiom:deZolt2» d a b f e h103 h104 h105
    exact h106 h102
  have h108 : NE A B := («lemma:NCdistinct» A B D h23).1
  have h109 : NE a b := («lemma:NCdistinct» a b d h25).1
  have h110 : EE A B a b := «lemma:trichotomy1» A B a b h107 h70 h108 h109
  exact h110

end Euclid
