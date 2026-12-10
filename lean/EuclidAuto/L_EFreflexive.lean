import EuclidAuto.Basic
import EuclidAuto.L_TCreflexive
import EuclidAuto.L_collinear4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:EFreflexive» (a p c b d : 𝕄) (h1 : BE a p c) (h2 : BE b p d) (h3 : NC a b c) :
    EF a b c d a b c d := by
  have h21 : NC a c d := by
    have hf : (CO a c d) → False := by
      intro h5
      have h6 : CO b p d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      have h7 : CO a p c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      have h10 : CO c d p := «lemma:collinear4» a c d p h5 (by bk) (by bk)
      have h15 : CO p c b := «lemma:collinear4» d p c b (by bk) (by bk) (by bk)
      have h16 : CO a p c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      have h19 : CO c b a := «lemma:collinear4» p c b a h15 (by bk) (by bk)
      exact nc_co_false h3 (show CO a b c by bk)
    exact nc_of_not_co hf
  have h22 : TR a c d := h21
  have h23 : TR a c b := (show NC a c b by bk)
  have h24 : TC a c d a c d := «lemma:TCreflexive» a c d h22
  have h25 : TC a c b a c b := «lemma:TCreflexive» a c b h23
  have h26 : ET a c d a c d := «axiom:congruentequal» a c d a c d h24
  have h27 : ET a c b a c b := «axiom:congruentequal» a c b a c b h25
  have h28 : CO a c p := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h1)))))
  have h30 : OS b a c d := ⟨p, h2, h28, (show NC a c b by bk)⟩
  have h31 : EF a b c d a b c d := «axiom:paste3» a c b a c b d d p p h27 h26 h2 (Or.inl h1) h2 (Or.inl h1)
  exact h31

end Euclid
