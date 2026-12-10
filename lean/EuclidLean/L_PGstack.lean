import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_Playfair
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_planeseparation
import EuclidLean.Prop30

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:PGstack» (F K H G M L : 𝕄) (h1 : PG F K H G) (h2 : PG G H M L) (h3 : BE K H M) :
    (PG F K M L) ∧ (BE F G L) := by
  have h4 : PR F K H G := h1.1
  have h5 : NC F K H := («lemma:parallelNC» F K H G h4).1
  have h6 : NC K H G := («lemma:parallelNC» F K H G h4).2.2.1
  have h7 : NC H K F := («lemma:NCorder» F K H h5).2.2.2.2
  have h10 : NE F K := («lemma:NCdistinct» F K H h5).1
  have h11 : PR G H M L := h2.1
  have h12 : NC G H M := («lemma:parallelNC» G H M L h11).1
  have h13 : NE G H := («lemma:NCdistinct» G H M h12).1
  have h14 : PR G H M L := h2.1
  have h15 : NC H M L := («lemma:parallelNC» G H M L h14).2.2.1
  have h16 : NE L M := («lemma:NCdistinct» H M L h15).2.2.2.2.1
  have h17 : K = K := «cn:equalityreflexive» K
  have h18 : H = H := «cn:equalityreflexive» H
  have h19 : M = M := «cn:equalityreflexive» M
  have h20 : CO F K K := Or.inr (Or.inr (Or.inl h17))
  have h21 : CO G H H := Or.inr (Or.inr (Or.inl h18))
  have h22 : CO L M M := Or.inr (Or.inr (Or.inl h19))
  have h23 : BE K H M := h3
  have h24 : PR F K G H := («lemma:parallelflip» F K H G h4).2.1
  have h25 : PR M L G H := «lemma:parallelsymmetric» G H M L h14
  have h26 : PR L M G H := («lemma:parallelflip» M L G H h25).1
  have h27 : PR F K L M := «proposition:30» F K G H L M K H M h24 h26 h23 h20 h21 h22 h10 h13 h16
  have h28 : PR F K M L := («lemma:parallelflip» F K L M h27).2.1
  have h33 : PG F K H G := h1
  have h34 : PG G H M L := h2
  have h35 : PR F G K H := h33.2
  have h36 : PR G L H M := h34.2
  have h37 : PR F G H K := («lemma:parallelflip» F G K H h35).2.1
  have h38 : CO K H M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23))))
  have h39 : CO H K M := («lemma:collinearorder» K H M h38).1
  have h40 : NE K M := («lemma:betweennotequal» K H M h23).2.2
  have h41 : NE M K := «lemma:inequalitysymmetric» K M h40
  have h42 : PR F G M K := «lemma:collinearparallel» F G H K M h37 h39 h41
  have h43 : CO H M K := («lemma:collinearorder» K H M h38).2.1
  have h44 : PR G L K M := «lemma:collinearparallel» G L H M K h36 h43 h40
  have h45 : PR G L M K := («lemma:parallelflip» G L K M h44).2.1
  have h46 : PR M K G L := «lemma:parallelsymmetric» G L M K h45
  have h47 : PR M K F G := «lemma:parallelsymmetric» F G M K h42
  have h48 : PR M K G F := («lemma:parallelflip» M K F G h47).2.1
  have h49 : CO G L F := «lemma:Playfair» M K G L F h46 h48
  have h50 : CO G F L := («lemma:collinearorder» G L F h49).2.2.2.1
  have h51 : NC F L M := («lemma:parallelNC» F K L M h27).2.1
  have h52 : NE L F := («lemma:NCdistinct» F L M h51).2.2.2.1
  have h53 : PR M K L F := «lemma:collinearparallel» M K G F L h48 h50 h52
  have h54 : PR L F M K := «lemma:parallelsymmetric» M K L F h53
  have h55 : PR F L K M := («lemma:parallelflip» L F M K h54).2.2
  have h56 : PG F K M L := ⟨h28, h55⟩
  have h57 : NC F K H := («lemma:parallelNC» F K H G h4).1
  have h58 : NE K H := («lemma:betweennotequal» K H M h23).2.1
  have h59 : BE K H M := h3
  have h61 : PR G H L M := («lemma:parallelflip» G H M L h14).2.1
  have h62 : TP G H L M := «lemma:paralleldef2B» G H L M h61
  have h63 : SS L M G H := h62.2.2.2
  have h64 : PR F K G H := («lemma:parallelflip» F K H G h4).2.1
  have h65 : PR G H F K := «lemma:parallelsymmetric» F K G H h64
  have h66 : TP G H F K := «lemma:paralleldef2B» G H F K h65
  have h67 : SS F K G H := h66.2.2.2
  have h68 : H = H := «cn:equalityreflexive» H
  have h69 : CO G H H := Or.inr (Or.inr (Or.inl h68))
  have h70 : NC G H K := («lemma:NCorder» K H G h6).2.2.2.2
  have h71 : OS K G H M := ⟨H, h59, h69, h70⟩
  have h72 : OS F G H M := «lemma:planeseparation» F K G H M h67 h71
  have h73 : OS M G H F := «lemma:oppositesidesymmetric» F G H M h72
  have h74 : OS L G H F := «lemma:planeseparation» L M G H F h63 h73
  obtain ⟨t, h75⟩ := id h74
  have h76 : BE L t F := h75.1
  have h77 : CO G H t := h75.2.1
  have h78 : CO F L G := («lemma:collinearorder» G F L h50).2.1
  have h79 : CO L t F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h76))))
  have h80 : CO F L t := («lemma:collinearorder» L t F h79).2.2.1
  have h81 : NE F L := («lemma:NCdistinct» F L M h51).1
  have h82 : CO L G t := «lemma:collinear4» F L G t h78 h80 h81
  have h83 : CO t G L := («lemma:collinearorder» L G t h82).2.2.2.2
  have h84 : CO t G H := («lemma:collinearorder» G H t h77).2.2.1
  have h89 : t = G := by
    have hf : (NE t G) → False := by
      intro h85
      have h86 : CO G L H := «lemma:collinear4» t G L H h83 h84 h85
      have h87 : CO G H L := («lemma:collinearorder» G L H h86).2.2.2.1
      have h88 : NC G H L := h75.2.2
      exact nc_co_false h88 h87
    exact Classical.byContradiction hf
  have h90 : BE L G F := by subst h89; exact h76
  have h91 : BE F G L := «axiom:betweennesssymmetry» L G F h90
  have h92 : (PG F K M L) ∧ (BE F G L) := ⟨h56, h91⟩
  exact h92

end Euclid
