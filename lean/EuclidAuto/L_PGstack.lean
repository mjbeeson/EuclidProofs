import EuclidAuto.Basic
import EuclidAuto.L_Playfair
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_parallelNC
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_planeseparation
import EuclidAuto.Prop30
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:PGstack» (F K H G M L : 𝕄) (h1 : PG F K H G) (h2 : PG G H M L) (h3 : BE K H M) :
    (PG F K M L) ∧ (BE F G L) := by
  have h4 : PR F K H G := h1.1
  have h5 : NC F K H := («lemma:parallelNC» F K H G h4).1
  have h6 : NC K H G := («lemma:parallelNC» F K H G h4).2.2.1
  have h11 : PR G H M L := h2.1
  have h12 : NC G H M := («lemma:parallelNC» G H M L h11).1
  have h14 : PR G H M L := h2.1
  have h15 : NC H M L := («lemma:parallelNC» G H M L h14).2.2.1
  have h20 : CO F K K := Or.inr (Or.inr (Or.inl (show K = K by bk)))
  have h21 : CO G H H := Or.inr (Or.inr (Or.inl (show H = H by bk)))
  have h22 : CO L M M := Or.inr (Or.inr (Or.inl (show M = M by bk)))
  have h27 : PR F K L M := «proposition:30» F K G H L M K H M (by bk) (by bk) (by bk) h20 h21 h22 (by bk) (by bk) (by bk)
  have h35 : PR F G K H := (show PG F K H G by bk).2
  have h36 : PR G L H M := (show PG G H M L by bk).2
  have h38 : CO K H M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K H M by bk)))))
  have h42 : PR F G M K := «lemma:collinearparallel» F G H K M (by bk) (by bk) (by bk)
  have h44 : PR G L K M := «lemma:collinearparallel» G L H M K h36 (by bk) (by bk)
  have h49 : CO G L F := «lemma:Playfair» M K G L F (by bk) (by bk)
  have h51 : NC F L M := («lemma:parallelNC» F K L M h27).2.1
  have h53 : PR M K L F := «lemma:collinearparallel» M K G F L (by bk) (by bk) (by bk)
  have h56 : PG F K M L := ⟨(show PR F K M L by bk), (show PR F L K M by bk)⟩
  have h57 : NC F K H := («lemma:parallelNC» F K H G h4).1
  have h62 : TP G H L M := «lemma:paralleldef2B» G H L M (by bk)
  have h63 : SS L M G H := h62.2.2.2
  have h66 : TP G H F K := «lemma:paralleldef2B» G H F K (by bk)
  have h67 : SS F K G H := h66.2.2.2
  have h69 : CO G H H := Or.inr (Or.inr (Or.inl (show H = H by bk)))
  have h71 : OS K G H M := ⟨H, (show BE K H M by bk), h69, (show NC G H K by bk)⟩
  have h72 : OS F G H M := «lemma:planeseparation» F K G H M h67 h71
  have h73 : OS M G H F := «lemma:oppositesidesymmetric» F G H M h72
  have h74 : OS L G H F := «lemma:planeseparation» L M G H F h63 h73
  obtain ⟨t, h75⟩ := id h74
  have h79 : CO L t F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE L t F by bk)))))
  have h82 : CO L G t := «lemma:collinear4» F L G t (by bk) (by bk) (by bk)
  have h89 : t = G := by
    have hf : (NE t G) → False := by
      intro h85
      have h86 : CO G L H := «lemma:collinear4» t G L H (by bk) (by bk) h85
      exact nc_co_false (show NC G H L by bk) (show CO G H L by bk)
    exact Classical.byContradiction hf
  have h90 : BE L G F := by have hr := (show BE L t F by bk); subst h89; exact hr
  exact (show (PG F K M L) ∧ (BE F G L) by bk)

end Euclid
