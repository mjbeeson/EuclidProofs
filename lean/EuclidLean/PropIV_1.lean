import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_insideoutside
import EuclidLean.L_layoff
import EuclidLean.L_layoffunique
import EuclidLean.L_lessthancongruence
import EuclidLean.L_ray4
import EuclidLean.L_trichotomy1
import EuclidLean.PropIII_02

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.1» (J G P Q B C K L : 𝕄) (h1 : CI J G P Q) (h2 : ON B J) (h3 : ON C J) (h4 : BE B G C) (h5 : NE K L) (h6 : ¬(LT B C K L)) :
    ∃ X, (ON X J) ∧ (EE C X K L) := by
  have h7 : NE B C := («lemma:betweennotequal» B G C h4).2.2
  have h8 : NE C B := «lemma:inequalitysymmetric» B C h7
  obtain ⟨X, h56⟩ : ∃ X, (ON X J) ∧ (EE C X K L) := by
    have hor : (LT K L B C) ∨ (¬(LT K L B C)) := Classical.byCases (fun h : LT K L B C => Or.inl h) (fun h => Or.inr h)
    rcases hor with h10 | h40
    · have h11 : EE B C C B := «cn:equalityreverse» B C
      have h12 : LT K L C B := «lemma:lessthancongruence» K L B C C B h10 h11
      obtain ⟨E, h13⟩ := id h12
      have h14 : BE C E B := h13.1
      have h15 : EE C E K L := h13.2
      have h16 : NE C E := («lemma:betweennotequal» C E B h14).2.1
      obtain ⟨H, h17⟩ := «postulate:Euclid3» C E h16
      have h18 : EE C E C E := «cn:congruencereflexive» C E
      have h19 : ON E H := ⟨C, E, C, h17, h18, h16⟩
      have h20 : IC E J := «proposition:III.02» J G P Q C B E h1 h3 h2 h14
      obtain ⟨F, h21⟩ := «lemma:extension» B C C E h7 h16
      have h22 : BE B C F := h21.1
      have h23 : EE C F C E := h21.2
      have h24 : ON F H := ⟨C, E, C, h17, h23, h16⟩
      have h25 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h2
      have h26 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h2
      have h27 : NE P Q := «axiom:nocollapse» G B P Q h25 h26
      have h28 : G = G := «cn:equalityreflexive» G
      have h29 : (G = G) ∨ (LT G G P Q) := Or.inl h28
      have h30 : IC G J := ⟨G, P, Q, h1, Or.inl h28⟩
      have h31 : BE G C F := «lemma:3.6a» B G C F h4 h22
      have h32 : OC F J := «lemma:insideoutside» J G P Q G C F h1 h27 h30 h3 h31
      obtain ⟨X, h33⟩ := «postulate:circle-circle» J G P Q E F H C C E h1 h20 h32 h17 h19 h24
      have h34 : ON X J := h33.1
      have h35 : ON X H := h33.2
      have h36 : EE C X C E := «axiom:circle-center-radius» H C C E X h17 h35
      have h37 : EE C X K L := «lemma:congruencetransitive» C X C E K L h36 h15
      have h38 : (ON X J) ∧ (EE C X K L) := ⟨h34, h37⟩
      exact ⟨X, h38⟩
    · have h41 : EE B C K L := «lemma:trichotomy1» B C K L h6 h40 h7 h5
      have h42 : EE C B K L := («lemma:congruenceflip» B C K L h41).2.1
      obtain ⟨X, h43⟩ := «lemma:layoff» C B C B h8 h8
      have h44 : RA C B X := h43.1
      have h45 : EE C X C B := h43.2
      have h46 : B = B := «cn:equalityreflexive» B
      have h47 : (BE C B B) ∨ (B = B) ∨ (BE C B B) := Or.inr (Or.inl h46)
      have h48 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl h46)) h8
      have h49 : EE C B C B := «cn:congruencereflexive» C B
      have h50 : X = B := «lemma:layoffunique» C B X B h44 h48 h45
      have h51 : B = X := «lemma:equalitysymmetric» X B h50
      have h52 : ON X J := by subst h50; exact h2
      have h53 : EE C X K L := «lemma:congruencetransitive» C X C B K L h45 h42
      have h54 : (ON X J) ∧ (EE C X K L) := ⟨h52, h53⟩
      exact ⟨X, h54⟩
  exact ⟨X, h56⟩

end Euclid
