import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearright
import EuclidAuto.L_droppedperpendicularunique
import EuclidAuto.L_oppositesideflip
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_planeseparation
import EuclidAuto.L_squareflip
import EuclidAuto.L_squareparallelogram
import EuclidAuto.Prop47B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:47» (A B C F G K H E D : 𝕄) (h1 : TR A B C) (h2 : RR B A C) (h3 : SQ A B F G) (h4 : OS G B A C) (h5 : SQ A C K H) (h6 : OS H C A B) (h7 : SQ B C E D) (h8 : OS D C B A) :
    ∃ X Y, (PG B X Y D) ∧ (BE B X C) ∧ (PG X C E Y) ∧ (BE D Y E) ∧ (EF A B F G B X Y D) ∧ (EF A C K H X C E Y) := by
  obtain ⟨M, L, h9⟩ := «proposition:47B» A B C F G E D h1 h2 h3 h4 h7 h8
  have h16 : NC A B C := h1
  have h18 : TR A C B := (show NC A C B by bk)
  have h19 : RR C A B := «lemma:8.2» B A C h2
  have h20 : SQ C B D E := «lemma:squareflip» B C E D h7
  have h21 : OS D B C A := «lemma:oppositesideflip» D C B A h8
  have h22 : PG B C E D := «lemma:squareparallelogram» B C E D h7
  have h23 : PR B C E D := h22.1
  have h24 : TP B C E D := «lemma:paralleldef2B» B C E D h23
  have h25 : SS E D B C := h24.2.2.2
  have h26 : OS E B C A := «lemma:planeseparation» E D B C A h25 h21
  obtain ⟨m, l, h28⟩ := «proposition:47B» A C B K H D E h18 h19 h5 h6 h20 h26
  have h35 : CO E l D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E l D by bk)))))
  have h36 : CO D L E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D L E by bk)))))
  have h39 : CO E l L := «lemma:collinear4» D E l L (by bk) (by bk) (by bk)
  have h42 : RR E L A := «lemma:collinearright» D L A E (by bk) h36 (by bk)
  have h43 : l = L := «lemma:droppedperpendicularunique» E l A L (by bk) h42 h39
  have h45 : BE L m A := by have hr := (show BE l m A by bk); subst h43; exact hr
  have h49 : CO L m A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h45))))
  have h50 : CO L M A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE L M A by bk)))))
  have h54 : CO A m M := «lemma:collinear4» L A m M (by bk) (by bk) (by bk)
  have h56 : CO B M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B M C by bk)))))
  have h58 : CO C m B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C m B by bk)))))
  have h61 : CO B M m := «lemma:collinear4» C B M m (by bk) (by bk) (by bk)
  have h73 : M = m := by
    have hf : (NE M m) → False := by
      intro h63
      have h67 : CO M A B := «lemma:collinear4» m M A B (by bk) (by bk) (by bk)
      have h71 : CO B A C := «lemma:collinear4» M B A C (by bk) (by bk) (by bk)
      exact nc_co_false h16 (show CO A B C by bk)
    exact Classical.byContradiction hf
  have h74 : EF A C K H C M l E := by have hr := (show EF A C K H C m l E by bk); subst h73; exact hr
  have h75 : EF A C K H C M L E := by subst h43; exact h74
  have h76 : EF A C K H M C E L := («axiom:EFpermutation» A C K H C M L E h75).2.2.2.1
  exact ⟨M, L, (show (PG B M L D) ∧ (BE B M C) ∧ (PG M C E L) ∧ (BE D L E) ∧ (EF A B F G B M L D) ∧ (EF A C K H M C E L) by bk)⟩

end Euclid
