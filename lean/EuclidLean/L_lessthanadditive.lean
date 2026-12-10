import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_6b
import EuclidLean.L_3_7a
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extension
import EuclidLean.L_layoffunique
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_outerconnectivity
import EuclidLean.L_ray4
import EuclidLean.L_trichotomy2

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:lessthanadditive» (A B C D E F : 𝕄) (h1 : LT A B C D) (h2 : BE A B E) (h3 : BE C D F) (h4 : EE B E D F) :
    LT A E C F := by
  obtain ⟨b, h5⟩ := id h1
  have h6 : BE C b D := h5.1
  have h7 : EE C b A B := h5.2
  have h8 : EE A B C b := «lemma:congruencesymmetric» C b A B h7
  have h9 : NE C b := («lemma:betweennotequal» C b D h6).2.1
  have h10 : NE B E := («lemma:betweennotequal» A B E h2).1
  obtain ⟨e, h11⟩ := «lemma:extension» C b B E h9 h10
  have h12 : EE b e B E := h11.2
  have h13 : EE B E b e := «lemma:congruencesymmetric» b e B E h12
  have h14 : BE C D F := h3
  have h15 : BE C b D := h5.1
  have h16 : BE C b F := «lemma:3.6b» C b D F h15 h14
  have h43 : ¬(BE b F e) := by
    intro h17
    have h18 : EE F D F D := «cn:congruencereflexive» F D
    have h19 : BE C b D := h5.1
    have h20 : BE C D F := h3
    have h21 : BE b D F := «lemma:3.6a» C b D F h19 h20
    have h22 : BE F D b := «axiom:betweennesssymmetry» b D F h21
    have h23 : LT F D F b := ⟨D, h22, h18⟩
    have h24 : EE F b b F := «cn:equalityreverse» F b
    have h25 : LT F D b F := «lemma:lessthancongruence» F D F b b F h23 h24
    have h26 : EE F D D F := «cn:equalityreverse» F D
    have h27 : LT D F b F := «lemma:lessthancongruence2» F D b F D F h25 h26
    have h28 : EE b e B E := h11.2
    have h29 : EE B E D F := h4
    have h30 : EE b e D F := «lemma:congruencetransitive» b e B E D F h28 h29
    have h31 : EE D F b e := «lemma:congruencesymmetric» b e D F h30
    have h32 : LT b e b F := «lemma:lessthancongruence2» D F b F b e h27 h31
    obtain ⟨q, h33⟩ := id h32
    have h34 : BE b q F := h33.1
    have h35 : EE b q b e := h33.2
    have h36 : NE b F := («lemma:betweennotequal» C b F h16).1
    have h37 : RA b F q := «lemma:ray4» b q F (Or.inl h34) h36
    have h38 : RA b F e := «lemma:ray4» b e F (Or.inr (Or.inr (h17))) h36
    have h39 : q = e := «lemma:layoffunique» b F q e h37 h38 h35
    have h40 : BE b e F := by subst h39; exact h34
    have h41 : BE F e F := «lemma:3.6a» b F e F h17 h40
    have h42 : ¬(BE F e F) := «axiom:betweennessidentity» F e
    exact h42 h41
  have h63 : NE F e := by
    intro h44
    have h45 : EE b e B E := h11.2
    have h46 : EE b F B E := by subst h44; exact h12
    have h47 : BE C b D := h5.1
    have h48 : BE C D F := h3
    have h49 : BE b D F := «lemma:3.6a» C b D F h47 h48
    have h50 : BE F D b := «axiom:betweennesssymmetry» b D F h49
    have h51 : EE F D F D := «cn:congruencereflexive» F D
    have h52 : LT F D F b := ⟨D, h50, h51⟩
    have h53 : EE F b b F := «cn:equalityreverse» F b
    have h54 : LT F D b F := «lemma:lessthancongruence» F D F b b F h52 h53
    have h55 : EE D F B E := «lemma:congruencesymmetric» B E D F h4
    have h56 : EE F D B E := («lemma:congruenceflip» D F B E h55).2.1
    have h57 : LT B E b F := «lemma:lessthancongruence2» F D b F B E h54 h56
    have h58 : EE b F b e := «lemma:congruencetransitive» b F B E b e h46 h13
    have h59 : LT B E b e := «lemma:lessthancongruence» B E b F b e h57 h58
    have h60 : EE b e B E := h11.2
    have h61 : LT B E B E := «lemma:lessthancongruence» B E b e B E h59 h60
    have h62 : ¬(LT B E B E) := «lemma:trichotomy2» B E B E h61
    exact h62 h61
  have h64 : BE C b e := h11.1
  have h65 : BE C b F := h16
  have h70 : BE b e F := by
    have hf : (¬(BE b e F)) → False := by
      intro h66
      have h67 : ¬(BE b F e) := h43
      have h68 : F = e := «lemma:outerconnectivity» C b F e h65 h64 h67 h66
      have h69 : NE F e := h63
      exact h69 h68
    exact Classical.byContradiction hf
  have h71 : BE C b e := h11.1
  have h72 : BE C e F := «lemma:3.7a» C b e F h71 h70
  have h73 : EE A B C b := h8
  have h74 : EE B E b e := h13
  have h75 : EE A E C e := «cn:sumofparts» A B C b E e h73 h74 h2 h71
  have h76 : EE C e A E := «lemma:congruencesymmetric» A E C e h75
  have h77 : LT A E C F := ⟨e, h72, h76⟩
  exact h77

end Euclid
