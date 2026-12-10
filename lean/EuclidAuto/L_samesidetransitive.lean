import EuclidAuto.Basic
import EuclidAuto.L_planeseparation
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:samesidetransitive» (P Q A B R : 𝕄) (h1 : SS P Q A B) (h2 : SS Q R A B) :
    SS P R A B := by
  obtain ⟨G, E, F, h3⟩ := id h2
  have h10 : OS Q A B G := ⟨E, (show BE Q E G by bk), (show CO A B E by bk), (show NC A B Q by bk)⟩
  have h11 : OS P A B G := «lemma:planeseparation» P Q A B G h1 h10
  obtain ⟨M, h12⟩ := id h11
  have h16 : SS P R A B := ⟨G, M, F, (show CO A B M by bk), (show CO A B F by bk), (show BE P M G by bk), (show BE R F G by bk), (show NC A B P by bk), (show NC A B R by bk)⟩
  exact h16

end Euclid
