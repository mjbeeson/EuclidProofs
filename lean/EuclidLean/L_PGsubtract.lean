import EuclidLean.Basic
import EuclidLean.L_NCorder
import EuclidLean.L_PGrotate
import EuclidLean.L_crossimpliesopposite
import EuclidLean.L_diagonalsbisect
import EuclidLean.L_parallelNC
import EuclidLean.Prop34

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:PGsubtract» (K L M N H G k l m n h g : 𝕄) (h1 : PG K L M N) (h2 : BE K H L) (h3 : BE N G M) (h4 : PG K H G N) (h5 : PG H L M G) (h6 : PG k l m n) (h7 : BE k h l) (h8 : BE n g m) (h9 : PG k h g n) (h10 : PG h l m g) (h11 : EF K L M N k l m n) (h12 : EF K H G N k h g n) :
    EF H L M G h l m g := by
  have h13 : PG H G N K := «lemma:PGrotate» K H G N h4
  have h14 : TC G H K K N G := («proposition:34» H G N K h13).2.2.2.2
  have h15 : ET G H K K N G := «axiom:congruentequal» G H K K N G h14
  have h16 : ET G H K N G K := («axiom:ETpermutation» G H K K N G h15).1
  have h17 : ET N G K G H K := «axiom:ETsymmetric» G H K N G K h16
  have h18 : ET N G K H K G := («axiom:ETpermutation» N G K G H K h17).1
  have h19 : ET H K G N G K := «axiom:ETsymmetric» N G K H K G h18
  have h20 : ET H K G K G N := («axiom:ETpermutation» H K G N G K h19).2.2.2.1
  have h21 : PR K H G N := h4.1
  have h22 : NC K H G := («lemma:parallelNC» K H G N h21).1
  have h23 : NC H K G := («lemma:NCorder» K H G h22).1
  obtain ⟨X, h24⟩ := «lemma:diagonalsbisect» K H G N h4
  have h25 : MI K X G := h24.1
  have h26 : MI H X N := h24.2
  have h27 : (BE K X G) ∧ (EE K X X G) := h25
  have h28 : BE K X G := h27.1
  have h29 : (BE H X N) ∧ (EE H X X N) := h26
  have h30 : BE H X N := h29.1
  have h31 : CR H N K G := ⟨X, h30, h28⟩
  have h32 : OS H K G N := («lemma:crossimpliesopposite» H N K G h31 h23).1
  have h33 : PG h g n k := «lemma:PGrotate» k h g n h9
  have h34 : TC g h k k n g := («proposition:34» h g n k h33).2.2.2.2
  have h35 : ET g h k k n g := «axiom:congruentequal» g h k k n g h34
  have h36 : ET g h k n g k := («axiom:ETpermutation» g h k k n g h35).1
  have h37 : ET n g k g h k := «axiom:ETsymmetric» g h k n g k h36
  have h38 : ET n g k h k g := («axiom:ETpermutation» n g k g h k h37).1
  have h39 : ET h k g n g k := «axiom:ETsymmetric» n g k h k g h38
  have h40 : ET h k g k g n := («axiom:ETpermutation» h k g n g k h39).2.2.2.1
  have h41 : PR k h g n := h9.1
  have h42 : NC k h g := («lemma:parallelNC» k h g n h41).1
  have h43 : NC h k g := («lemma:NCorder» k h g h42).1
  obtain ⟨x, h44⟩ := «lemma:diagonalsbisect» k h g n h9
  have h45 : MI k x g := h44.1
  have h46 : MI h x n := h44.2
  have h47 : (BE k x g) ∧ (EE k x x g) := h45
  have h48 : BE k x g := h47.1
  have h49 : (BE h x n) ∧ (EE h x x n) := h46
  have h50 : BE h x n := h49.1
  have h51 : CR h n k g := ⟨x, h50, h48⟩
  have h52 : OS h k g n := («lemma:crossimpliesopposite» h n k g h51 h43).1
  have h53 : OS h k g n := («lemma:crossimpliesopposite» h n k g h51 h43).1
  have h54 : EF K H G N k h g n := h12
  have h55 : EF K H G N h g n k := («axiom:EFpermutation» K H G N k h g n h54).1
  have h56 : EF h g n k K H G N := «axiom:EFsymmetric» K H G N h g n k h55
  have h57 : EF h g n k H G N K := («axiom:EFpermutation» h g n k K H G N h56).1
  have h58 : EF H G N K h g n k := «axiom:EFsymmetric» h g n k H G N K h57
  have h59 : EF H G N K h k n g := («axiom:EFpermutation» H G N K h g n k h58).2.2.2.2.2.2
  have h60 : EF h k n g H G N K := «axiom:EFsymmetric» H G N K h k n g h59
  have h61 : EF h k n g H K N G := («axiom:EFpermutation» h k n g H G N K h60).2.2.2.2.2.2
  have h62 : EF H K N G h k n g := «axiom:EFsymmetric» h k n g H K N G h61
  have h63 : ET H K G h k g := «axiom:halvesofequals» H K G N h k g n h20 h32 h40 h53 h62
  have h64 : ET K G N H K G := «axiom:ETsymmetric» H K G K G N h20
  have h65 : ET K G N h k g := «axiom:ETtransitive» K G N H K G h k g h64 h63
  have h66 : ET K G N k g n := «axiom:ETtransitive» K G N h k g k g n h65 h40
  have h67 : ET K G N g n k := («axiom:ETpermutation» K G N k g n h66).1
  have h68 : ET g n k K G N := «axiom:ETsymmetric» K G N g n k h67
  have h69 : ET g n k G N K := («axiom:ETpermutation» g n k K G N h68).1
  have h70 : ET G N K g n k := «axiom:ETsymmetric» g n k G N K h69
  have h71 : EF K L M N l m n k := («axiom:EFpermutation» K L M N k l m n h11).1
  have h72 : EF l m n k K L M N := «axiom:EFsymmetric» K L M N l m n k h71
  have h73 : EF l m n k L M N K := («axiom:EFpermutation» l m n k K L M N h72).1
  have h74 : EF L M N K l m n k := «axiom:EFsymmetric» l m n k L M N K h73
  have h75 : BE M G N := «axiom:betweennesssymmetry» N G M h3
  have h76 : BE m g n := «axiom:betweennesssymmetry» n g m h8
  have h77 : EF L M G K l m g k := «axiom:cutoff2» M G N m g n K k L l h75 h76 h70 h74
  have h78 : EF L M G K m l k g := («axiom:EFpermutation» L M G K l m g k h77).2.2.2.1
  have h79 : EF m l k g L M G K := «axiom:EFsymmetric» L M G K m l k g h78
  have h80 : EF m l k g M L K G := («axiom:EFpermutation» m l k g L M G K h79).2.2.2.1
  have h81 : EF M L K G m l k g := «axiom:EFsymmetric» m l k g M L K G h80
  have h82 : BE L H K := «axiom:betweennesssymmetry» K H L h2
  have h83 : BE l h k := «axiom:betweennesssymmetry» k h l h7
  have h84 : EF M L H G m l h g := «axiom:cutoff2» L H K l h k G g M m h82 h83 h63 h81
  have h85 : EF M L H G h l m g := («axiom:EFpermutation» M L H G m l h g h84).2.2.2.2.2.1
  have h86 : EF h l m g M L H G := «axiom:EFsymmetric» M L H G h l m g h85
  have h87 : EF h l m g H L M G := («axiom:EFpermutation» h l m g M L H G h86).2.2.2.2.2.1
  have h88 : EF H L M G h l m g := «axiom:EFsymmetric» h l m g H L M G h87
  exact h88

end Euclid
