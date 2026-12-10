import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_droppedperpendicularunique
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesideflip
import EuclidLean.L_paralleldef2B
import EuclidLean.L_planeseparation
import EuclidLean.L_squareflip
import EuclidLean.L_squareparallelogram
import EuclidLean.Prop47B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:47» (A B C F G K H E D : 𝕄) (h1 : TR A B C) (h2 : RR B A C) (h3 : SQ A B F G) (h4 : OS G B A C) (h5 : SQ A C K H) (h6 : OS H C A B) (h7 : SQ B C E D) (h8 : OS D C B A) :
    ∃ X Y, (PG B X Y D) ∧ (BE B X C) ∧ (PG X C E Y) ∧ (BE D Y E) ∧ (EF A B F G B X Y D) ∧ (EF A C K H X C E Y) := by
  obtain ⟨M, L, h9⟩ := «proposition:47B» A B C F G E D h1 h2 h3 h4 h7 h8
  have h10 : PG B M L D := h9.1
  have h11 : BE B M C := h9.2.1
  have h12 : PG M C E L := h9.2.2.1
  have h13 : BE D L E := h9.2.2.2.1
  have h14 : RR D L A := h9.2.2.2.2.2.1
  have h15 : EF A B F G B M L D := h9.2.2.2.2.2.2
  have h16 : NC A B C := h1
  have h17 : NC A C B := («lemma:NCorder» A B C h16).2.2.2.1
  have h18 : TR A C B := h17
  have h19 : RR C A B := «lemma:8.2» B A C h2
  have h20 : SQ C B D E := «lemma:squareflip» B C E D h7
  have h21 : OS D B C A := «lemma:oppositesideflip» D C B A h8
  have h22 : PG B C E D := «lemma:squareparallelogram» B C E D h7
  have h23 : PR B C E D := h22.1
  have h24 : TP B C E D := «lemma:paralleldef2B» B C E D h23
  have h25 : SS E D B C := h24.2.2.2
  have h26 : OS E B C A := «lemma:planeseparation» E D B C A h25 h21
  have h27 : (TR A C B) ∧ (RR C A B) ∧ (SQ A C K H) ∧ (OS H C A B) ∧ (SQ A B F G) ∧ (OS G B A C) ∧ (SQ C B D E) ∧ (OS E B C A) := ⟨h18, h19, h5, h6, h3, h4, h20, h26⟩
  obtain ⟨m, l, h28⟩ := «proposition:47B» A C B K H D E h18 h19 h5 h6 h20 h26
  have h29 : BE E l D := h28.2.2.2.1
  have h30 : BE l m A := h28.2.2.2.2.1
  have h31 : EF A C K H C m l E := h28.2.2.2.2.2.2
  have h32 : NE E D := («lemma:betweennotequal» E l D h29).2.2
  have h33 : NE D E := «lemma:inequalitysymmetric» E D h32
  have h34 : RR E l A := h28.2.2.2.2.2.1
  have h35 : CO E l D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h29))))
  have h36 : CO D L E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))
  have h37 : CO D E L := («lemma:collinearorder» D L E h36).2.2.2.1
  have h38 : CO D E l := («lemma:collinearorder» E l D h35).2.2.1
  have h39 : CO E l L := «lemma:collinear4» D E l L h38 h37 h33
  have h40 : NE L E := («lemma:betweennotequal» D L E h13).1
  have h41 : NE E L := «lemma:inequalitysymmetric» L E h40
  have h42 : RR E L A := «lemma:collinearright» D L A E h14 h36 h41
  have h43 : l = L := «lemma:droppedperpendicularunique» E l A L h34 h42 h39
  have h44 : L = l := «lemma:equalitysymmetric» l L h43
  have h45 : BE L m A := by subst h43; exact h30
  have h46 : BE C m B := h28.2.1
  have h47 : BE L M A := h9.2.2.2.2.1
  have h48 : BE C M B := «axiom:betweennesssymmetry» B M C h11
  have h49 : CO L m A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h45))))
  have h50 : CO L M A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h47))))
  have h51 : CO L A m := («lemma:collinearorder» L m A h49).2.2.2.1
  have h52 : CO L A M := («lemma:collinearorder» L M A h50).2.2.2.1
  have h53 : NE L A := («lemma:betweennotequal» L M A h47).2.2
  have h54 : CO A m M := «lemma:collinear4» L A m M h51 h52 h53
  have h55 : CO M m A := («lemma:collinearorder» A m M h54).2.2.2.2
  have h56 : CO B M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
  have h57 : CO C B M := («lemma:collinearorder» B M C h56).2.2.1
  have h58 : CO C m B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h46))))
  have h59 : CO C B m := («lemma:collinearorder» C m B h58).2.2.2.1
  have h60 : NE C B := («lemma:betweennotequal» C M B h48).2.2
  have h61 : CO B M m := «lemma:collinear4» C B M m h57 h59 h60
  have h62 : CO M m B := («lemma:collinearorder» B M m h61).2.1
  have h73 : M = m := by
    have hf : (NE M m) → False := by
      intro h63
      have h64 : CO m M A := («lemma:collinearorder» M m A h55).1
      have h65 : CO m M B := («lemma:collinearorder» M m B h62).1
      have h66 : NE m M := «lemma:inequalitysymmetric» M m h63
      have h67 : CO M A B := «lemma:collinear4» m M A B h64 h65 h66
      have h68 : CO M B A := («lemma:collinearorder» M A B h67).2.2.2.1
      have h69 : CO M B C := («lemma:collinearorder» B M C h56).1
      have h70 : NE M B := («lemma:betweennotequal» C M B h48).1
      have h71 : CO B A C := «lemma:collinear4» M B A C h68 h69 h70
      have h72 : CO A B C := («lemma:collinearorder» B A C h71).1
      exact nc_co_false h16 h72
    exact Classical.byContradiction hf
  have h74 : EF A C K H C M l E := by subst h73; exact h31
  have h75 : EF A C K H C M L E := by subst h43; exact h74
  have h76 : EF A C K H M C E L := («axiom:EFpermutation» A C K H C M L E h75).2.2.2.1
  have h77 : (PG B M L D) ∧ (BE B M C) ∧ (PG M C E L) ∧ (BE D L E) ∧ (EF A B F G B M L D) ∧ (EF A C K H M C E L) := ⟨h10, h11, h12, h13, h15, h76⟩
  exact ⟨M, L, h77⟩

end Euclid
