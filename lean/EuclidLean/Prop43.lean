import EuclidLean.Basic
import EuclidLean.L_PGflip
import EuclidLean.Prop34

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:43» (A B C D H E F G K : 𝕄) (h1 : PG A B C D) (h2 : BE A H D) (h3 : BE A E B) (h4 : BE D F C) (h5 : BE B G C) (h6 : BE A K C) (h7 : PG E A H K) (h8 : PG G K F C) :
    EF K G B E D F K H := by
  have h9 : PG B A D C := «lemma:PGflip» A B C D h1
  have h10 : TC A B C C D A := («proposition:34» B A D C h9).2.2.2.2
  have h11 : ET A B C C D A := «axiom:congruentequal» A B C C D A h10
  have h12 : TC A E K K H A := («proposition:34» E A H K h7).2.2.2.2
  have h13 : ET A E K K H A := «axiom:congruentequal» A E K K H A h12
  have h14 : TC K G C C F K := («proposition:34» G K F C h8).2.2.2.2
  have h15 : ET K G C C F K := «axiom:congruentequal» K G C C F K h14
  have h16 : ET K G C K C F := («axiom:ETpermutation» K G C C F K h15).2.2.2.2
  have h17 : ET K C F K G C := «axiom:ETsymmetric» K G C K C F h16
  have h18 : ET K C F K C G := («axiom:ETpermutation» K C F K G C h17).2.1
  have h19 : ET K C G K C F := «axiom:ETsymmetric» K C F K C G h18
  have h20 : ET A B C A C D := («axiom:ETpermutation» A B C C D A h11).2.2.2.2
  have h21 : ET A C D A B C := «axiom:ETsymmetric» A B C A C D h20
  have h22 : ET A C D A C B := («axiom:ETpermutation» A C D A B C h21).2.1
  have h23 : ET A C B A C D := «axiom:ETsymmetric» A C D A C B h22
  have h24 : EF A K G B A K F D := «axiom:cutoff1» A K C A K C B G D F h6 h6 h5 h4 h19 h23
  have h25 : BE B E A := «axiom:betweennesssymmetry» A E B h3
  have h26 : BE D H A := «axiom:betweennesssymmetry» A H D h2
  have h27 : ET A E K H A K := («axiom:ETpermutation» A E K K H A h13).1
  have h28 : ET H A K A E K := «axiom:ETsymmetric» A E K H A K h27
  have h29 : ET H A K E A K := («axiom:ETpermutation» H A K A E K h28).2.2.1
  have h30 : ET E A K H A K := «axiom:ETsymmetric» H A K E A K h29
  have h31 : EF A K G B F D A K := («axiom:EFpermutation» A K G B A K F D h24).2.2.1
  have h32 : EF F D A K A K G B := «axiom:EFsymmetric» A K G B F D A K h31
  have h33 : EF F D A K G B A K := («axiom:EFpermutation» F D A K A K G B h32).2.2.1
  have h34 : EF G B A K F D A K := «axiom:EFsymmetric» F D A K G B A K h33
  have h35 : EF G B E K F D H K := «axiom:cutoff2» B E A D H A K K G F h25 h26 h30 h34
  have h36 : EF G B E K D F K H := («axiom:EFpermutation» G B E K F D H K h35).2.2.2.1
  have h37 : EF D F K H G B E K := «axiom:EFsymmetric» G B E K D F K H h36
  have h38 : EF D F K H K G B E := («axiom:EFpermutation» D F K H G B E K h37).2.2.2.2.1
  have h39 : EF K G B E D F K H := «axiom:EFsymmetric» D F K H K G B E h38
  exact h39

end Euclid
