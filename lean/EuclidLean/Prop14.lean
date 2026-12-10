import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_supplements
import EuclidLean.Prop04
import EuclidLean.Prop07

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:14» (A B C D E : 𝕄) (h1 : RT A B C D B E) (h2 : RA B C D) (h3 : OS E D B A) :
    (SU A B C D E) ∧ (BE A B E) := by
  obtain ⟨a, b, e, c, d, h4⟩ := id h1
  have h5 : SU a b c d e := h4.1
  have h6 : EA A B C a b c := h4.2.1
  have h7 : EA D B E d b e := h4.2.2
  have h8 : EA a b c A B C := «lemma:equalanglessymmetric» A B C a b c h6
  have h9 : EA d b e D B E := «lemma:equalanglessymmetric» D B E d b e h7
  have h10 : NC A B C := «lemma:equalanglesNC» a b c A B C h8
  have h11 : NE A B := («lemma:NCdistinct» A B C h10).1
  have h12 : NC D B E := «lemma:equalanglesNC» d b e D B E h9
  have h13 : NE B E := («lemma:NCdistinct» D B E h12).2.1
  obtain ⟨T, h14⟩ := «lemma:extension» A B B E h11 h13
  have h15 : BE A B T := h14.1
  have h16 : EE B T B E := h14.2
  have h17 : EE B D B D := «cn:congruencereflexive» B D
  have h18 : EA D B E d b e := h4.2.2
  have h19 : EA A B C a b c := h4.2.1
  have h20 : SU A B C D T := ⟨h2, h15⟩
  have h21 : EA a b c A B C := «lemma:equalanglessymmetric» A B C a b c h19
  have h22 : EA d b e D B E := «lemma:equalanglessymmetric» D B E d b e h18
  have h23 : EA d b e D B T := «lemma:supplements» a b c A B C d e D T h21 h5 h20
  have h24 : EA D B E D B T := «lemma:equalanglestransitive» D B E d b e D B T h18 h23
  have h25 : EA D B T D B E := «lemma:equalanglessymmetric» D B E D B T h24
  have h26 : CO A B T := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
  have h27 : NE B T := («lemma:betweennotequal» A B T h15).1
  have h28 : NE T B := «lemma:inequalitysymmetric» B T h27
  have h29 : B = B := «cn:equalityreflexive» B
  have h30 : CO A B B := Or.inr (Or.inr (Or.inl h29))
  have h31 : NC T B C := «lemma:NChelper» A B C T B h10 h26 h30 h28
  have h32 : NC C B T := («lemma:NCorder» T B C h31).2.2.2.2
  have h33 : CO B C D := «lemma:rayimpliescollinear» B C D h2
  have h34 : CO C B D := («lemma:collinearorder» B C D h33).1
  have h35 : NE D B := («lemma:NCdistinct» D B E h12).1
  have h36 : CO C B B := Or.inr (Or.inr (Or.inl h29))
  have h37 : NC D B T := «lemma:NChelper» C B T D B h32 h34 h36 h35
  have h38 : EE D T D E := («proposition:04» B D B D T E h17 h16 h25).1
  have h39 : EE T D E D := («lemma:congruenceflip» D T D E h38).1
  have h40 : EE T B E B := («lemma:congruenceflip» B T B E h16).1
  have h41 : CO D B B := Or.inr (Or.inr (Or.inl h29))
  have h42 : OS A D B E := «lemma:oppositesidesymmetric» E D B A h3
  obtain ⟨m, h43⟩ := id h42
  have h44 : BE A m E := h43.1
  have h45 : CO D B m := h43.2.1
  have h46 : NC D B E := h12
  have h47 : BE E m A := «axiom:betweennesssymmetry» A m E h44
  have h48 : BE T B A := «axiom:betweennesssymmetry» A B T h15
  have h49 : (CO D B B) ∧ (CO D B m) ∧ (BE T B A) ∧ (BE E m A) ∧ (NC D B T) ∧ (NC D B E) := ⟨h41, h45, h48, h47, h37, h12⟩
  have h50 : SS T E D B := ⟨A, B, m, h41, h45, h48, h47, h37, h46⟩
  have h51 : NE B C := («lemma:NCdistinct» T B C h31).2.1
  have h52 : NE C B := «lemma:inequalitysymmetric» B C h51
  have h53 : T = E := «proposition:07» D B T E h35 h39 h40 h50
  have h54 : BE A B E := by subst h53; exact h15
  have h55 : SU A B C D E := ⟨h2, h54⟩
  have h56 : (SU A B C D E) ∧ (BE A B E) := ⟨h55, h54⟩
  exact h56

end Euclid
