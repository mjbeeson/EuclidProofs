import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_6b
import EuclidAuto.L_layoffunique
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_ray4
import EuclidAuto.L_trichotomy2
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:subtractequals» (A B C D E : 𝕄) (h1 : BE A B C) (h2 : BE A D E) (h3 : EE B C D E) (h4 : BE A C E) :
    BE A B D := by
  have h25 : ¬(BE A D B) := by
    intro h5
    have h6 : BE A D C := «lemma:3.6b» A D B C h5 h1
    have h7 : BE A D C := «lemma:3.6b» A D B C h5 h1
    have h8 : BE B C E := «lemma:3.6a» A B C E h1 h4
    have h10 : LT B C B E := ⟨C, h8, (show EE B C B C by bk)⟩
    have h11 : EE B E E B := «cn:equalityreverse» B E
    have h12 : LT B C E B := «lemma:lessthancongruence» B C B E E B h10 h11
    have h13 : BE D C E := «lemma:3.6a» A D C E h7 h4
    have h14 : BE D B C := «lemma:3.6a» A D B C h5 h1
    have h15 : BE D B E := «lemma:3.6b» D B C E h14 h13
    have h18 : LT E B E D := ⟨B, (show BE E B D by bk), (show EE E B E B by bk)⟩
    have h19 : EE E D D E := «cn:equalityreverse» E D
    have h20 : LT E B D E := «lemma:lessthancongruence» E B E D D E h18 h19
    have h21 : LT B C D E := «lemma:lessthantransitive» B C E B D E h12 h20
    have h23 : LT B C B C := «lemma:lessthancongruence» B C D E B C h21 (by bk)
    have h24 : ¬(LT B C B C) := «lemma:trichotomy2» B C B C h23
    exact h24 h23
  have h39 : BE A B D := by
    have hf : (¬(BE A B D)) → False := by
      intro h26
      have h28 : BE A B E := «lemma:3.6b» A B C E h1 h4
      have h29 : B = D := «axiom:connectivity» A B E D h28 (by bk) h26 h25
      have h31 : EE A B A D := by have hr := (show EE A B A B by bk); subst h29; exact hr
      have h32 : EE A C A E := «cn:sumofparts» A B A D C E h31 h3 h1 (by bk)
      have h33 : BE A B E := by subst h29; exact h2
      have h35 : RA A B E := «lemma:ray4» A E B (Or.inr (Or.inr (h33))) (by bk)
      have h36 : RA A B C := «lemma:ray4» A C B (Or.inr (Or.inr (h1))) (by bk)
      have h37 : C = E := «lemma:layoffunique» A B C E h36 h35 h32
      exact (show NE C E by bk) h37
    exact Classical.byContradiction hf
  exact h39

end Euclid
