import EuclidAuto.Basic
import EuclidAuto.L_NCorder
import EuclidAuto.L_collinearorder

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:samesidesymmetric» (P Q A B : 𝕄) (h1 : SS P Q A B) :
    (SS Q P A B) ∧ (SS P Q B A) ∧ (SS Q P B A) := by
  obtain ⟨G, E, F, h2⟩ := id h1
  have h3 : CO A B E := h2.1
  have h4 : CO A B F := h2.2.1
  have h5 : BE P E G := h2.2.2.1
  have h6 : BE Q F G := h2.2.2.2.1
  have h7 : NC A B P := h2.2.2.2.2.1
  have h8 : NC A B Q := h2.2.2.2.2.2
  have h9 : SS Q P A B := ⟨G, F, E, h4, h3, h6, h5, h8, h7⟩
  have h10 : CO B A E := («lemma:collinearorder» A B E h3).1
  have h11 : CO B A F := («lemma:collinearorder» A B F h4).1
  have h12 : NC B A P := («lemma:NCorder» A B P h7).1
  have h13 : NC B A Q := («lemma:NCorder» A B Q h8).1
  have h14 : SS P Q B A := ⟨G, E, F, h10, h11, h5, h6, h12, h13⟩
  have h15 : SS Q P B A := ⟨G, F, E, h11, h10, h6, h5, h13, h12⟩
  have h16 : (SS Q P A B) ∧ (SS P Q B A) ∧ (SS Q P B A) := ⟨h9, h14, h15⟩
  exact h16

end Euclid
