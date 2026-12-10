import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_betweennesspreserved
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_doublereverse
import EuclidLean.L_extension
import EuclidLean.L_pointreflectionisometry
import EuclidLean.L_rightangleNC

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rightreflection» (A B C E a b c : 𝕄) (h1 : RR A B C) (h2 : MI A E a) (h3 : MI B E b) (h4 : MI C E c) :
    RR a b c := by
  obtain ⟨D, h5⟩ := id h1
  have h6 : NE B C := h5.2.2.2
  have h7 : BE A B D := h5.1
  have h8 : EE A C D C := h5.2.2.1
  have h9 : NE B C := h5.2.2.2
  have h10 : NC A B C := «lemma:rightangleNC» A B C h1
  have h11 : NE A C := («lemma:NCdistinct» A B C h10).2.2.1
  have h12 : NE A B := («lemma:betweennotequal» A B D h7).2.1
  have h13 : EE A B a b := «lemma:pointreflectionisometry» A E a B b h2 h3 h12
  have h14 : EE A C a c := «lemma:pointreflectionisometry» A E a C c h2 h4 h11
  have h15 : EE B C b c := «lemma:pointreflectionisometry» B E b C c h3 h4 h9
  have h75 : RR a b c := by
    have hor : (D = E) ∨ (NE D E) := Classical.byCases (fun h : D = E => Or.inl h) (fun h => Or.inr h)
    rcases hor with h17 | h44
    · have h18 : EE B E E b := h3.2
      have h19 : EE C E E c := h4.2
      have h20 : BE A B D := h5.1
      have h21 : EE A B a b := h13
      have h22 : EE A E E a := h2.2
      have h23 : EE A D D a := by subst h17; exact h22
      have h24 : EE A D a D := («lemma:congruenceflip» A D D a h23).2.2
      have h25 : EE B E E b := h3.2
      have h26 : EE B D D b := by subst h17; exact h18
      have h27 : EE B D b D := («lemma:congruenceflip» B D D b h26).2.2
      have h28 : EE D B D b := («lemma:congruenceflip» B D b D h27).1
      have h29 : BE a b D := «lemma:betweennesspreserved» A B a b D D h21 h24 h27 h20
      have h30 : EE a b A B := «lemma:congruencesymmetric» A B a b h21
      have h31 : EE A B D B := h5.2.1
      have h32 : EE a b D B := «lemma:congruencetransitive» a b A B D B h30 h31
      have h33 : EE a b D b := «lemma:congruencetransitive» a b D B D b h32 h28
      have h34 : EE a c A C := «lemma:congruencesymmetric» A C a c h14
      have h35 : EE A C D C := h5.2.2.1
      have h36 : EE a c D C := «lemma:congruencetransitive» a c A C D C h34 h35
      have h37 : EE C E E c := h4.2
      have h38 : EE C D D c := by subst h17; exact h19
      have h39 : EE D C D c := («lemma:congruenceflip» C D D c h38).2.1
      have h40 : EE a c D c := «lemma:congruencetransitive» a c D C D c h36 h39
      have h41 : NE b c := «axiom:nocollapse» B C b c h9 h15
      have h42 : RR a b c := ⟨D, h29, h33, h40, h41⟩
      exact h42
    · obtain ⟨d, h45⟩ := «lemma:extension» D E D E h44 h44
      have h46 : BE D E d := h45.1
      have h47 : EE E d D E := h45.2
      have h48 : EE E D d E := («lemma:doublereverse» E d D E h47).1
      have h49 : EE D E E d := («lemma:congruenceflip» E D d E h48).1
      have h50 : MI D E d := ⟨h46, h49⟩
      have h51 : NE B D := («lemma:betweennotequal» A B D h7).1
      have h52 : EE B D b d := «lemma:pointreflectionisometry» B E b D d h3 h50 h51
      have h53 : EE A C D C := h5.2.2.1
      have h54 : NE D C := «axiom:nocollapse» A C D C h11 h53
      have h55 : EE D C d c := «lemma:pointreflectionisometry» D E d C c h50 h4 h54
      have h56 : EE a c A C := «lemma:congruencesymmetric» A C a c h14
      have h57 : EE a c D C := «lemma:congruencetransitive» a c A C D C h56 h53
      have h58 : EE a c d c := «lemma:congruencetransitive» a c D C d c h57 h55
      have h59 : NE b c := «axiom:nocollapse» B C b c h9 h15
      have h60 : BE A B D := h5.1
      have h61 : EE A B a b := h13
      have h62 : NE A D := («lemma:betweennotequal» A B D h60).2.2
      have h63 : EE A D a d := «lemma:pointreflectionisometry» A E a D d h2 h50 h62
      have h64 : EE B D b d := h52
      have h65 : BE a b d := «lemma:betweennesspreserved» A B a b D d h61 h63 h64 h60
      have h66 : EE a b A B := «lemma:congruencesymmetric» A B a b h61
      have h67 : EE A B D B := h5.2.1
      have h68 : EE a b D B := «lemma:congruencetransitive» a b A B D B h66 h67
      have h69 : EE D B d b := («lemma:congruenceflip» B D b d h64).1
      have h70 : EE a b d b := «lemma:congruencetransitive» a b D B d b h68 h69
      have h71 : EE a c d c := h58
      have h72 : NE b c := h59
      have h73 : RR a b c := ⟨d, h65, h70, h71, h72⟩
      exact h73
  exact h75

end Euclid
