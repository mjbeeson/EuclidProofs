import EuclidLean.Basic
import EuclidLean.L_NCorder
import EuclidLean.L_collinearorder
import EuclidLean.L_crossimpliesopposite
import EuclidLean.L_diagonalsbisect
import EuclidLean.L_parallelNC
import EuclidLean.L_rayimpliescollinear
import EuclidLean.Prop34
import EuclidLean.Prop39

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:parallelogramunique» (A B C D c d : 𝕄) (h1 : PG A B C D) (h2 : PG A B c d) (h3 : RA A D d) (h4 : EF A B C D A B c d) :
    D = d := by
  have h5 : TC B A D D C B := («proposition:34» A B C D h1).2.2.2.2
  have h6 : TC B A d d c B := («proposition:34» A B c d h2).2.2.2.2
  have h7 : ET B A D D C B := «axiom:congruentequal» B A D D C B h5
  have h8 : ET B A d d c B := «axiom:congruentequal» B A d d c B h6
  have h9 : ET B A D B D C := («axiom:ETpermutation» B A D D C B h7).2.2.2.2
  have h10 : ET B D C B A D := «axiom:ETsymmetric» B A D B D C h9
  have h11 : ET B D C A B D := («axiom:ETpermutation» B D C B A D h10).2.2.1
  have h12 : ET A B D B D C := «axiom:ETsymmetric» B D C A B D h11
  have h13 : ET B A d B d c := («axiom:ETpermutation» B A d d c B h8).2.2.2.2
  have h14 : ET B d c B A d := «axiom:ETsymmetric» B A d B d c h13
  have h15 : ET B d c A B d := («axiom:ETpermutation» B d c B A d h14).2.2.1
  have h16 : ET A B d B d c := «axiom:ETsymmetric» B d c A B d h15
  obtain ⟨X, h17⟩ := «lemma:diagonalsbisect» A B C D h1
  have h18 : MI A X C := h17.1
  have h19 : MI B X D := h17.2
  have h20 : (BE A X C) ∧ (EE A X X C) := h18
  have h21 : BE A X C := h20.1
  have h22 : (BE B X D) ∧ (EE B X X D) := h19
  have h23 : BE B X D := h22.1
  have h24 : CR A C B D := ⟨X, h21, h23⟩
  obtain ⟨Y, h25⟩ := «lemma:diagonalsbisect» A B c d h2
  have h26 : MI A Y c := h25.1
  have h27 : MI B Y d := h25.2
  have h28 : (BE A Y c) ∧ (EE A Y Y c) := h26
  have h29 : BE A Y c := h28.1
  have h30 : (BE B Y d) ∧ (EE B Y Y d) := h27
  have h31 : BE B Y d := h30.1
  have h32 : CR A c B d := ⟨Y, h29, h31⟩
  have h33 : PR A B C D := h1.1
  have h34 : NC A B D := («lemma:parallelNC» A B C D h33).2.2.2
  have h35 : PR A B c d := h2.1
  have h36 : NC A B d := («lemma:parallelNC» A B c d h35).2.2.2
  have h37 : OS A B D C := («lemma:crossimpliesopposite» A C B D h24 h34).1
  have h38 : OS A B d c := («lemma:crossimpliesopposite» A c B d h32 h36).1
  have h39 : ET A B D A B d := «axiom:halvesofequals» A B D C A B d c h12 h37 h16 h38 h4
  have h40 : ET A B D d A B := («axiom:ETpermutation» A B D A B d h39).2.2.2.2
  have h41 : ET d A B A B D := «axiom:ETsymmetric» A B D d A B h40
  have h42 : ET d A B D A B := («axiom:ETpermutation» d A B A B D h41).2.2.2.2
  have h43 : ET D A B d A B := «axiom:ETsymmetric» d A B D A B h42
  obtain ⟨Z, h44⟩ := id h3
  have h45 : BE Z A d := h44.1
  have h46 : BE Z A D := h44.2
  have h47 : BE D A Z := «axiom:betweennesssymmetry» Z A D h46
  have h48 : BE d A Z := «axiom:betweennesssymmetry» Z A d h45
  have h49 : A = A := «cn:equalityreflexive» A
  have h50 : CO A B A := Or.inr (Or.inl h49)
  have h51 : SS D d A B := ⟨Z, A, A, h50, h50, h47, h48, h34, h36⟩
  have h52 : NC D A B := («lemma:NCorder» A B D h34).2.2.1
  have h53 : NC d A B := («lemma:NCorder» A B d h36).2.2.1
  have h54 : TR D A B := h52
  have h55 : TR d A B := h53
  have h56 : CO A D d := «lemma:rayimpliescollinear» A D d h3
  have h57 : CO D d A := («lemma:collinearorder» A D d h56).2.1
  have h62 : D = d := by
    have hf : (NE D d) → False := by
      intro h58
      have h59 : PR D d A B := «proposition:39» D A B d h54 h55 h51 h43 h58
      have h60 : NC D d A := («lemma:parallelNC» D d A B h59).1
      have h61 : CO D d A := h57
      exact nc_co_false h60 h61
    exact Classical.byContradiction hf
  exact h62

end Euclid
