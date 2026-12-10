import EuclidAuto.Basic
import EuclidAuto.L_centerunique
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_radiiequal
import EuclidAuto.Prop02
import EuclidAuto.BK
set_option maxHeartbeats 0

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
      have h11 : EE F Q P Q := by have hr := (show EE F Q F Q by bk); subst h8; exact hr
      have h12 : ON Q J := ⟨P, Q, F, h3, h11, h1⟩
      have h30 : EE P Q p q := by
        have hor : (F = p) ∨ (NE F p) := Classical.byCases (fun h : F = p => Or.inl h) (fun h => Or.inr h)
        rcases hor with h14 | h23
        · have h17 : EE F q p q := by have hr := (show EE F q F q by bk); subst h14; exact hr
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
          have h40 : EE F q p q := by have hr := (show EE F q F q by bk); subst h36; exact hr
          have h41 : ON q J := ⟨p, q, F, h6, h40, h2⟩
          have h42 : EE F q F C := «lemma:radiiequal» J F p q q C h6 h41 h34
          have h43 : EE p q F C := by subst h36; exact h42
          have h46 : EE P Q p q := «lemma:congruencetransitive» P Q F C p q (by bk) (by bk)
          exact h46
        · obtain ⟨D, h49⟩ := «proposition:02» F p q h48 h2
          have h50 : ON D J := ⟨p, q, F, h6, h49, h2⟩
          have h51 : EE F C F D := «lemma:radiiequal» J F p q C D h6 h34 h50
          have h53 : EE P Q F D := «lemma:congruencetransitive» P Q F C F D (by bk) h51
          have h54 : EE P Q p q := «lemma:congruencetransitive» P Q F D p q h53 h49
          exact h54
      exact h56
  exact h58

end Euclid
