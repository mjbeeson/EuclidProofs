import EuclidLean.Basic
import EuclidLean.L_NCorder
import EuclidLean.L_TCreflexive
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:EFreflexive» (a p c b d : 𝕄) (h1 : BE a p c) (h2 : BE b p d) (h3 : NC a b c) :
    EF a b c d a b c d := by
  have h4 : NC a c b := («lemma:NCorder» a b c h3).2.2.2.1
  have h21 : NC a c d := by
    have hf : (CO a c d) → False := by
      intro h5
      have h6 : CO b p d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      have h7 : CO a p c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      have h8 : CO a c p := («lemma:collinearorder» a p c h7).2.2.2.1
      have h9 : NE a c := («lemma:betweennotequal» a p c h1).2.2
      have h10 : CO c d p := «lemma:collinear4» a c d p h5 h8 h9
      have h11 : CO d p c := («lemma:collinearorder» c d p h10).2.1
      have h12 : CO d p b := («lemma:collinearorder» b p d h6).2.2.2.2
      have h13 : NE p d := («lemma:betweennotequal» b p d h2).1
      have h14 : NE d p := «lemma:inequalitysymmetric» p d h13
      have h15 : CO p c b := «lemma:collinear4» d p c b h11 h12 h14
      have h16 : CO a p c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      have h17 : CO p c a := («lemma:collinearorder» a p c h16).2.1
      have h18 : NE p c := («lemma:betweennotequal» a p c h1).1
      have h19 : CO c b a := «lemma:collinear4» p c b a h15 h17 h18
      have h20 : CO a b c := («lemma:collinearorder» c b a h19).2.2.2.2
      exact nc_co_false h3 h20
    exact nc_of_not_co hf
  have h22 : TR a c d := h21
  have h23 : TR a c b := h4
  have h24 : TC a c d a c d := «lemma:TCreflexive» a c d h22
  have h25 : TC a c b a c b := «lemma:TCreflexive» a c b h23
  have h26 : ET a c d a c d := «axiom:congruentequal» a c d a c d h24
  have h27 : ET a c b a c b := «axiom:congruentequal» a c b a c b h25
  have h28 : CO a c p := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h1)))))
  have h29 : NC a c b := («lemma:NCorder» a b c h3).2.2.2.1
  have h30 : OS b a c d := ⟨p, h2, h28, h29⟩
  have h31 : EF a b c d a b c d := «axiom:paste3» a c b a c b d d p p h27 h26 h2 (Or.inl h1) h2 (Or.inl h1)
  exact h31

end Euclid
