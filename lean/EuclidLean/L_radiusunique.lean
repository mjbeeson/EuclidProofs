import EuclidLean.Basic
import EuclidLean.L_centerunique
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_radiiequal
import EuclidLean.Prop02

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:radiusunique» (P Q p q J F G : 𝕄) (h1 : NE P Q) (h2 : NE p q) (h3 : CI J F P Q) (h4 : CI J G p q) :
    EE P Q p q := by
  have h5 : F = G := «lemma:centerunique» J F P Q G p q h3 h4
  have h6 : CI J F p q := by subst h5; exact h4
  have h58 : EE P Q p q := by
    have hor : (F = P) ∨ (NE F P) := Classical.byCases (fun h : F = P => Or.inl h) (fun h => Or.inr h)
    rcases hor with h8 | h32
    · obtain ⟨C⟩ : Nonempty 𝕄 := ⟨F⟩
      have h9 : EE F C F C := «cn:congruencereflexive» F C
      have h10 : EE F Q F Q := «cn:congruencereflexive» F Q
      have h11 : EE F Q P Q := by subst h8; exact h10
      have h12 : ON Q J := ⟨P, Q, F, h3, h11, h1⟩
      have h30 : EE P Q p q := by
        have hor : (F = p) ∨ (NE F p) := Classical.byCases (fun h : F = p => Or.inl h) (fun h => Or.inr h)
        rcases hor with h14 | h23
        · have h15 : EE F q F q := «cn:congruencereflexive» F q
          have h16 : p = F := «lemma:equalitysymmetric» F p h14
          have h17 : EE F q p q := by subst h14; exact h15
          have h18 : ON q J := ⟨p, q, F, h6, h17, h2⟩
          have h19 : EE F Q F q := «lemma:radiiequal» J F p q Q q h6 h12 h18
          have h20 : EE P Q F q := by subst h8; exact h19
          have h21 : EE P Q p q := by subst h14; exact h20
          exact h21
        · obtain ⟨c, h24⟩ := «proposition:02» F p q h23 h2
          have h25 : ON c J := ⟨p, q, F, h6, h24, h2⟩
          have h26 : EE F Q F c := «lemma:radiiequal» J F p q Q c h6 h12 h25
          have h27 : EE P Q F c := by subst h8; exact h26
          have h28 : EE P Q p q := «lemma:congruencetransitive» P Q F c p q h27 h24
          exact h28
      exact h30
    · obtain ⟨C, h33⟩ := «proposition:02» F P Q h32 h1
      have h34 : ON C J := ⟨P, Q, F, h3, h33, h1⟩
      have h56 : EE P Q p q := by
        have hor : (F = p) ∨ (NE F p) := Classical.byCases (fun h : F = p => Or.inl h) (fun h => Or.inr h)
        rcases hor with h36 | h48
        · have h37 : CI J p p q := by subst h36; exact h6
          have h38 : p = F := «lemma:equalitysymmetric» F p h36
          have h39 : EE F q F q := «cn:congruencereflexive» F q
          have h40 : EE F q p q := by subst h36; exact h39
          have h41 : ON q J := ⟨p, q, F, h6, h40, h2⟩
          have h42 : EE F q F C := «lemma:radiiequal» J F p q q C h6 h41 h34
          have h43 : EE p q F C := by subst h36; exact h42
          have h44 : EE P Q F C := «lemma:congruencesymmetric» F C P Q h33
          have h45 : EE F C p q := «lemma:congruencesymmetric» p q F C h43
          have h46 : EE P Q p q := «lemma:congruencetransitive» P Q F C p q h44 h45
          exact h46
        · obtain ⟨D, h49⟩ := «proposition:02» F p q h48 h2
          have h50 : ON D J := ⟨p, q, F, h6, h49, h2⟩
          have h51 : EE F C F D := «lemma:radiiequal» J F p q C D h6 h34 h50
          have h52 : EE P Q F C := «lemma:congruencesymmetric» F C P Q h33
          have h53 : EE P Q F D := «lemma:congruencetransitive» P Q F C F D h52 h51
          have h54 : EE P Q p q := «lemma:congruencetransitive» P Q F D p q h53 h49
          exact h54
      exact h56
  exact h58

end Euclid
