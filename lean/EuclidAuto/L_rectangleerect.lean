import EuclidAuto.Basic
import EuclidAuto.L_PGrectangle
import EuclidAuto.L_twoperpsparallel
import EuclidAuto.Prop33B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rectangleerect» (D A B C : 𝕄) (h1 : RR D A B) (h2 : RR A B C) (h3 : EE A D B C) (h4 : SS D C A B) :
    RE A B C D := by
  have h5 : PR D A B C := «lemma:twoperpsparallel» D A B C h1 h2 h4
  have h8 : (PR D C A B) ∧ (EE D C A B) := «proposition:33B» D A C B (by bk) (by bk) h4
  have h13 : PG A B C D := ⟨(show PR A B C D by bk), (show PR A D B C by bk)⟩
  have h14 : RE A B C D := «lemma:PGrectangle» A B C D h13 h1
  exact h14

end Euclid
