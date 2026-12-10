import EuclidAuto.Basic
import EuclidAuto.L_3_7a
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_differenceofparts
import EuclidAuto.L_extension
import EuclidAuto.L_lessthanadditive
import EuclidAuto.L_lessthanbetween
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:21helper» (B A E C : 𝕄) (h1 : TG B A A E B E) (h2 : BE A E C) :
    TT B A A C B E E C := by
  obtain ⟨H, h3⟩ := id h1
  have h20 : NE B E := by
    intro h8
    have h9 : LT B B B H := by have hr := (show LT B E B H by bk); subst h8; exact hr
    obtain ⟨K, h10⟩ := id h9
    have h16 : B = K := by
      have hf : (NE B K) → False := by
        intro h13
        have h14 : NE B B := «axiom:nocollapse» B K B B h13 (by bk)
        exact h14 (show B = B by bk)
      exact Classical.byContradiction hf
    have h17 : BE B B H := by have hr := (show BE B K H by bk); subst h16; exact hr
    exact (show NE B B by bk) (show B = B by bk)
  obtain ⟨F, h22⟩ := «lemma:extension» B A A C (by bk) (by bk)
  obtain ⟨G, h26⟩ := «lemma:extension» B E E C h20 (by bk)
  have h31 : LT A E A C := ⟨E, h2, (show EE A E A E by bk)⟩
  have h32 : LT A E A F := «lemma:lessthancongruence» A E A C A F h31 (by bk)
  have h33 : LT A H A F := «lemma:lessthancongruence2» A E A F A H h32 (by bk)
  have h34 : RA A H F := ⟨B, (show BE B A F by bk), (show BE B A H by bk)⟩
  have h35 : BE A H F := «lemma:lessthanbetween» A H F h33 h34
  have h36 : EE E C H F := «lemma:differenceofparts» A E A H C F (by bk) (by bk) h2 h35
  have h37 : EE E G H F := «lemma:congruencetransitive» E G E C H F (by bk) h36
  have h42 : BE B H F := «lemma:3.7a» B A H F (by bk) (by bk)
  have h43 : LT B G B F := «lemma:lessthanadditive» B E B H G F (by bk) (by bk) h42 h37
  have h44 : TG B A A C B G := ⟨F, (show BE B A F by bk), (show EE A F A C by bk), h43⟩
  have h45 : TT B A A C B E E C := ⟨G, (show BE B E G by bk), (show EE E G E C by bk), h44⟩
  exact h45

end Euclid
