import EuclidLean.Basic
import EuclidLean.L_NCorder
import EuclidLean.L_PGrotate
import EuclidLean.L_crossimpliesopposite
import EuclidLean.L_diagonalsbisect
import EuclidLean.L_parallelNC
import EuclidLean.L_trapezoiddiagonals
import EuclidLean.Prop34

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:PGadd» (K L M N H G k l m n h g : 𝕄) (h1 : PG K L M N) (h2 : BE K H L) (h3 : BE N G M) (h4 : PG K H G N) (h5 : PG H L M G) (h6 : PG k l m n) (h7 : BE k h l) (h8 : BE n g m) (h9 : PG k h g n) (h10 : PG h l m g) (h11 : EF K H G N k h g n) (h12 : EF H L M G h l m g) :
    EF K L M N k l m n := by
  have h13 : PG L M G H := «lemma:PGrotate» H L M G h5
  have h14 : TC M L H H G M := («proposition:34» L M G H h13).2.2.2.2
  have h15 : ET M L H H G M := «axiom:congruentequal» M L H H G M h14
  have h16 : ET M L H G M H := («axiom:ETpermutation» M L H H G M h15).1
  have h17 : ET G M H M L H := «axiom:ETsymmetric» M L H G M H h16
  have h18 : ET G M H L H M := («axiom:ETpermutation» G M H M L H h17).1
  have h19 : ET L H M G M H := «axiom:ETsymmetric» G M H L H M h18
  have h20 : ET L H M H M G := («axiom:ETpermutation» L H M G M H h19).2.2.2.1
  have h21 : PR H L M G := h5.1
  have h22 : NC H L M := («lemma:parallelNC» H L M G h21).1
  have h23 : NC L H M := («lemma:NCorder» H L M h22).1
  obtain ⟨Z, h24⟩ := «lemma:diagonalsbisect» H L M G h5
  have h25 : MI H Z M := h24.1
  have h26 : MI L Z G := h24.2
  have h27 : (BE H Z M) ∧ (EE H Z Z M) := h25
  have h28 : BE H Z M := h27.1
  have h29 : (BE L Z G) ∧ (EE L Z Z G) := h26
  have h30 : BE L Z G := h29.1
  have h31 : CR L G H M := ⟨Z, h30, h28⟩
  have h32 : OS L H M G := («lemma:crossimpliesopposite» L G H M h31 h23).1
  have h33 : PG L M N K := «lemma:PGrotate» K L M N h1
  have h34 : BE L H K := «axiom:betweennesssymmetry» K H L h2
  obtain ⟨X, h35⟩ := «lemma:trapezoiddiagonals» L M N K H h33 h34
  have h36 : BE M X K := h35.1
  have h37 : BE N X H := h35.2
  have h38 : BE K X M := «axiom:betweennesssymmetry» M X K h36
  obtain ⟨Y, h39⟩ := «lemma:diagonalsbisect» K L M N h1
  have h40 : MI K Y M := h39.1
  have h41 : MI L Y N := h39.2
  have h42 : (BE K Y M) ∧ (EE K Y Y M) := h40
  have h43 : BE K Y M := h42.1
  have h44 : (BE L Y N) ∧ (EE L Y Y N) := h41
  have h45 : BE L Y N := h44.1
  have h46 : BE N Y L := «axiom:betweennesssymmetry» L Y N h45
  have h47 : PG l m g h := «lemma:PGrotate» h l m g h10
  have h48 : TC m l h h g m := («proposition:34» l m g h h47).2.2.2.2
  have h49 : ET m l h h g m := «axiom:congruentequal» m l h h g m h48
  have h50 : ET m l h g m h := («axiom:ETpermutation» m l h h g m h49).1
  have h51 : ET g m h m l h := «axiom:ETsymmetric» m l h g m h h50
  have h52 : ET g m h l h m := («axiom:ETpermutation» g m h m l h h51).1
  have h53 : ET l h m g m h := «axiom:ETsymmetric» g m h l h m h52
  have h54 : ET l h m h m g := («axiom:ETpermutation» l h m g m h h53).2.2.2.1
  have h55 : PR h l m g := h10.1
  have h56 : NC h l m := («lemma:parallelNC» h l m g h55).1
  have h57 : NC l h m := («lemma:NCorder» h l m h56).1
  obtain ⟨z, h58⟩ := «lemma:diagonalsbisect» h l m g h10
  have h59 : MI h z m := h58.1
  have h60 : MI l z g := h58.2
  have h61 : (BE h z m) ∧ (EE h z z m) := h59
  have h62 : BE h z m := h61.1
  have h63 : (BE l z g) ∧ (EE l z z g) := h60
  have h64 : BE l z g := h63.1
  have h65 : CR l g h m := ⟨z, h64, h62⟩
  have h66 : OS l h m g := («lemma:crossimpliesopposite» l g h m h65 h57).1
  have h67 : PG l m n k := «lemma:PGrotate» k l m n h6
  have h68 : BE l h k := «axiom:betweennesssymmetry» k h l h7
  obtain ⟨x, h69⟩ := «lemma:trapezoiddiagonals» l m n k h h67 h68
  have h70 : BE m x k := h69.1
  have h71 : BE n x h := h69.2
  have h72 : BE k x m := «axiom:betweennesssymmetry» m x k h70
  obtain ⟨y, h73⟩ := «lemma:diagonalsbisect» k l m n h6
  have h74 : MI k y m := h73.1
  have h75 : MI l y n := h73.2
  have h76 : (BE k y m) ∧ (EE k y y m) := h74
  have h77 : BE k y m := h76.1
  have h78 : (BE l y n) ∧ (EE l y y n) := h75
  have h79 : BE l y n := h78.1
  have h80 : BE n y l := «axiom:betweennesssymmetry» l y n h79
  have h81 : EF H L M G l m g h := («axiom:EFpermutation» H L M G h l m g h12).1
  have h82 : EF l m g h H L M G := «axiom:EFsymmetric» H L M G l m g h h81
  have h83 : EF l m g h L M G H := («axiom:EFpermutation» l m g h H L M G h82).1
  have h84 : EF L M G H l m g h := «axiom:EFsymmetric» l m g h L M G H h83
  have h85 : EF L M G H l h g m := («axiom:EFpermutation» L M G H l m g h h84).2.2.2.2.2.2
  have h86 : EF l h g m L M G H := «axiom:EFsymmetric» L M G H l h g m h85
  have h87 : EF l h g m L H G M := («axiom:EFpermutation» l h g m L M G H h86).2.2.2.2.2.2
  have h88 : EF L H G M l h g m := «axiom:EFsymmetric» l h g m L H G M h87
  have h89 : ET L H M l h m := «axiom:halvesofequals» L H M G l h m g h20 h32 h54 h66 h88
  have h90 : ET H M G L H M := «axiom:ETsymmetric» L H M H M G h20
  have h91 : ET H M G l h m := «axiom:ETtransitive» H M G L H M l h m h90 h89
  have h92 : ET H M G h m g := «axiom:ETtransitive» H M G l h m h m g h91 h54
  have h93 : ET H M G g m h := («axiom:ETpermutation» H M G h m g h92).2.2.2.1
  have h94 : ET g m h H M G := «axiom:ETsymmetric» H M G g m h h93
  have h95 : ET g m h G M H := («axiom:ETpermutation» g m h H M G h94).2.2.2.1
  have h96 : ET G M H g m h := «axiom:ETsymmetric» g m h G M H h95
  have h97 : ET L H M h l m := («axiom:ETpermutation» L H M l h m h89).2.2.1
  have h98 : ET h l m L H M := «axiom:ETsymmetric» L H M h l m h97
  have h99 : ET h l m H L M := («axiom:ETpermutation» h l m L H M h98).2.2.1
  have h100 : ET H L M h l m := «axiom:ETsymmetric» h l m H L M h99
  have h101 : EF K H G N k n g h := («axiom:EFpermutation» K H G N k h g n h11).2.2.2.2.2.2
  have h102 : EF k n g h K H G N := «axiom:EFsymmetric» K H G N k n g h h101
  have h103 : EF k n g h K N G H := («axiom:EFpermutation» k n g h K H G N h102).2.2.2.2.2.2
  have h104 : EF K N G H k n g h := «axiom:EFsymmetric» k n g h K N G H h103
  have h105 : EF K N M H k n m h := «axiom:paste2» N G M n g m H h K k X x h3 h8 h96 h104 h38 h37 h72 h71
  have h106 : EF K N M H n k h m := («axiom:EFpermutation» K N M H k n m h h105).2.2.2.1
  have h107 : EF n k h m K N M H := «axiom:EFsymmetric» K N M H n k h m h106
  have h108 : EF n k h m N K H M := («axiom:EFpermutation» n k h m K N M H h107).2.2.2.1
  have h109 : EF N K H M n k h m := «axiom:EFsymmetric» n k h m N K H M h108
  have h110 : EF N K L M n k l m := «axiom:paste2» K H L k h l M m N n Y y h2 h7 h100 h109 h46 h43 h80 h77
  have h111 : EF N K L M k l m n := («axiom:EFpermutation» N K L M n k l m h110).1
  have h112 : EF k l m n N K L M := «axiom:EFsymmetric» N K L M k l m n h111
  have h113 : EF k l m n K L M N := («axiom:EFpermutation» k l m n N K L M h112).1
  have h114 : EF K L M N k l m n := «axiom:EFsymmetric» k l m n K L M N h113
  exact h114

end Euclid
