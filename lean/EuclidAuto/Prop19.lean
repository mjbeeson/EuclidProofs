import EuclidAuto.Basic
import EuclidAuto.L_angledistinct
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_trichotomy1
import EuclidAuto.Prop05
import EuclidAuto.Prop18
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:19» (A B C : 𝕄) (h1 : TR A B C) (h2 : AO B C A A B C) :
    LT A B A C := by
  have h3 : NC A B C := h1
  have h16 : ¬(EE A C A B) := by
    intro h6
    have h8 : IS A B C := ⟨h1, (show EE A B A C by bk)⟩
    have h9 : EA A B C A C B := «proposition:05» A B C h8
    have h13 : EA B C A A B C := «lemma:equalanglestransitive» B C A A C B A B C (by bk) (by bk)
    have h14 : AO B C A B C A := «lemma:angleorderrespectscongruence» B C A A B C B C A h2 h13
    have h15 : ¬(AO B C A B C A) := «lemma:angletrichotomy» B C A B C A h14
    exact h15 h14
  have h26 : ¬(LT A C A B) := by
    intro h17
    have h18 : TR A C B := (show NC A C B by bk)
    have h19 : AO C B A A C B := «proposition:18» A C B h18 h17
    have h21 : AO A B C A C B := «lemma:angleorderrespectscongruence2» C B A A C B A B C h19 (by bk)
    have h23 : AO A B C B C A := «lemma:angleorderrespectscongruence» A B C A C B B C A h21 (by bk)
    have h25 : ¬(AO A B C B C A) := «lemma:angletrichotomy» B C A A B C (by bk)
    exact h25 h23
  have h28 : NE A B := («lemma:angledistinct» A B C A B C (by bk)).1
  have h29 : NE A C := («lemma:angledistinct» A B C A B C (by bk)).2.2.1
  have h33 : LT A B A C := by
    have hf : (¬(LT A B A C)) → False := by
      intro h30
      have h31 : EE A B A C := «lemma:trichotomy1» A B A C h30 h26 h28 h29
      exact h16 (show EE A C A B by bk)
    exact Classical.byContradiction hf
  exact h33

end Euclid
