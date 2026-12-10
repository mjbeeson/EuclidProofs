import EuclidLean.Basic
import EuclidLean.L_NCorder
import EuclidLean.L_collinearorder

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:samesideflip» (P Q A B : 𝕄) (h1 : SS P Q A B) :
    SS P Q B A := by
  obtain ⟨r, p, q, h2⟩ := id h1
  have h3 : CO A B p := h2.1
  have h4 : CO A B q := h2.2.1
  have h5 : BE P p r := h2.2.2.1
  have h6 : BE Q q r := h2.2.2.2.1
  have h7 : NC A B P := h2.2.2.2.2.1
  have h8 : NC A B Q := h2.2.2.2.2.2
  have h9 : CO B A p := («lemma:collinearorder» A B p h3).1
  have h10 : CO B A q := («lemma:collinearorder» A B q h4).1
  have h11 : NC B A P := («lemma:NCorder» A B P h7).1
  have h12 : NC B A Q := («lemma:NCorder» A B Q h8).1
  have h13 : SS P Q B A := ⟨r, p, q, h9, h10, h5, h6, h11, h12⟩
  exact h13

end Euclid
