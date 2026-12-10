import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_6b
import EuclidAuto.L_3_7a
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_layoffunique
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_outerconnectivity
import EuclidAuto.L_ray4
import EuclidAuto.L_trichotomy2
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:lessthanadditive» (A B C D E F : 𝕄) (h1 : LT A B C D) (h2 : BE A B E) (h3 : BE C D F) (h4 : EE B E D F) :
    LT A E C F := by
  obtain ⟨b, h5⟩ := id h1
  obtain ⟨e, h11⟩ := «lemma:extension» C b B E (by bk) (by bk)
  have h16 : BE C b F := «lemma:3.6b» C b D F (by bk) (by bk)
  have h43 : ¬(BE b F e) := by
    intro h17
    have h21 : BE b D F := «lemma:3.6a» C b D F (by bk) (by bk)
    have h23 : LT F D F b := ⟨D, (show BE F D b by bk), (show EE F D F D by bk)⟩
    have h24 : EE F b b F := «cn:equalityreverse» F b
    have h25 : LT F D b F := «lemma:lessthancongruence» F D F b b F h23 h24
    have h26 : EE F D D F := «cn:equalityreverse» F D
    have h27 : LT D F b F := «lemma:lessthancongruence2» F D b F D F h25 h26
    have h30 : EE b e D F := «lemma:congruencetransitive» b e B E D F (by bk) (by bk)
    have h32 : LT b e b F := «lemma:lessthancongruence2» D F b F b e h27 (by bk)
    obtain ⟨q, h33⟩ := id h32
    have h37 : RA b F q := «lemma:ray4» b q F (Or.inl (show BE b q F by bk)) (by bk)
    have h38 : RA b F e := «lemma:ray4» b e F (Or.inr (Or.inr (h17))) (by bk)
    have h39 : q = e := «lemma:layoffunique» b F q e h37 h38 (by bk)
    have h40 : BE b e F := by have hr := (show BE b q F by bk); subst h39; exact hr
    have h41 : BE F e F := «lemma:3.6a» b F e F h17 h40
    have h42 : ¬(BE F e F) := «axiom:betweennessidentity» F e
    exact h42 h41
  have h63 : NE F e := by
    intro h44
    have h46 : EE b F B E := by have hr := (show EE b e B E by bk); subst h44; exact hr
    have h49 : BE b D F := «lemma:3.6a» C b D F (by bk) (by bk)
    have h52 : LT F D F b := ⟨D, (show BE F D b by bk), (show EE F D F D by bk)⟩
    have h53 : EE F b b F := «cn:equalityreverse» F b
    have h54 : LT F D b F := «lemma:lessthancongruence» F D F b b F h52 h53
    have h57 : LT B E b F := «lemma:lessthancongruence2» F D b F B E h54 (by bk)
    have h58 : EE b F b e := «lemma:congruencetransitive» b F B E b e h46 (by bk)
    have h59 : LT B E b e := «lemma:lessthancongruence» B E b F b e h57 h58
    have h61 : LT B E B E := «lemma:lessthancongruence» B E b e B E h59 (by bk)
    have h62 : ¬(LT B E B E) := «lemma:trichotomy2» B E B E h61
    exact h62 h61
  have h70 : BE b e F := by
    have hf : (¬(BE b e F)) → False := by
      intro h66
      have h68 : F = e := «lemma:outerconnectivity» C b F e (by bk) (by bk) (by bk) h66
      exact (show NE F e by bk) h68
    exact Classical.byContradiction hf
  have h72 : BE C e F := «lemma:3.7a» C b e F (by bk) h70
  have h75 : EE A E C e := «cn:sumofparts» A B C b E e (by bk) (by bk) h2 (by bk)
  have h77 : LT A E C F := ⟨e, h72, (show EE C e A E by bk)⟩
  exact h77

end Euclid
