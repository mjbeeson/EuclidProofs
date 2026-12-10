import EuclidLean.Basic
import EuclidLean.L_planeseparation

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:samesidetransitive» (P Q A B R : 𝕄) (h1 : SS P Q A B) (h2 : SS Q R A B) :
    SS P R A B := by
  obtain ⟨G, E, F, h3⟩ := id h2
  have h4 : CO A B E := h3.1
  have h5 : CO A B F := h3.2.1
  have h6 : BE Q E G := h3.2.2.1
  have h7 : BE R F G := h3.2.2.2.1
  have h8 : NC A B Q := h3.2.2.2.2.1
  have h9 : NC A B R := h3.2.2.2.2.2
  have h10 : OS Q A B G := ⟨E, h6, h4, h8⟩
  have h11 : OS P A B G := «lemma:planeseparation» P Q A B G h1 h10
  obtain ⟨M, h12⟩ := id h11
  have h13 : BE P M G := h12.1
  have h14 : CO A B M := h12.2.1
  have h15 : NC A B P := h12.2.2
  have h16 : SS P R A B := ⟨G, M, F, h14, h5, h13, h7, h15, h9⟩
  exact h16

end Euclid
