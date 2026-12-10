import EuclidAuto.Basic
import EuclidAuto.L_circlePasch
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_layoff
import EuclidAuto.L_layoffunique
import EuclidAuto.L_ray4
import EuclidAuto.PropIII_02
import EuclidAuto.PropIV_5
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:Pasch» (A B C E F : 𝕄) (h1 : TR A B C) (h2 : BE B E C) (h3 : NC B C F) :
    ∃ X, (CO E F X) ∧ ((BE A X B) ∨ (BE A X C) ∨ (X = A)) := by
  have h4 : NC A B C := h1
  have h9 : CO B C E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h2)))))
  have h13 : NE E F := by
    intro h10
    have h12 : CO B C F := by subst h10; exact h9
    exact nc_co_false h3 h12
  have h18 : NE E A := by
    intro h15
    have h17 : CO B C A := by subst h15; exact h9
    exact nc_co_false (show NC B C A by bk) h17
  obtain ⟨O, J, h19⟩ := «proposition:IV.5» A B C h4
  have h31 : NE O A := by
    intro h25
    have h28 : EE A B A A := by have hr := (show EE O B O A by bk); subst h25; exact hr
    have h29 : NE A A := «axiom:nocollapse» A B A A (by bk) h28
    exact h29 (show A = A by bk)
  have h33 : ON A J := ⟨O, A, O, (show CI J O O A by bk), (show EE O A O A by bk), h31⟩
  have h34 : IC E J := «proposition:III.02» J O O A B C E (by bk) (by bk) (by bk) h2
  obtain ⟨P, Q, h35⟩ := «postulate:line-circle» J O O A E F (by bk) h34 (by bk)
  have h41 : EE O P O A := «axiom:circle-center-radius» J O O A P (by bk) (by bk)
  have h42 : EE O Q O A := «axiom:circle-center-radius» J O O A Q (by bk) (by bk)
  have h46 : CO P E Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P E Q by bk)))))
  have h49 : CO F E Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F E Q by bk)))))
  have h51 : CO F P Q := «lemma:collinear4» E F P Q (by bk) (by bk) h13
  have h62 : NE P B := by
    intro h56
    have h57 : CO E F B := by have hr := (show CO E F P by bk); subst h56; exact hr
    have h60 : CO B F C := «lemma:collinear4» E B F C (by bk) (by bk) (by bk)
    exact nc_co_false h3 (show CO B C F by bk)
  have h69 : NE P C := by
    intro h63
    have h64 : CO E F C := by have hr := (show CO E F P by bk); subst h63; exact hr
    have h67 : CO C F B := «lemma:collinear4» E C F B (by bk) (by bk) (by bk)
    exact nc_co_false h3 (show CO B C F by bk)
  have h76 : NE Q B := by
    intro h70
    have h71 : CO E F B := by have hr := (show CO E F Q by bk); subst h70; exact hr
    have h74 : CO B F C := «lemma:collinear4» E B F C (by bk) (by bk) (by bk)
    exact nc_co_false h3 (show CO B C F by bk)
  have h83 : NE Q C := by
    intro h77
    have h78 : CO E F C := by have hr := (show CO E F Q by bk); subst h77; exact hr
    have h81 : CO C F B := «lemma:collinear4» E C F B (by bk) (by bk) (by bk)
    exact nc_co_false h3 (show CO B C F by bk)
  obtain ⟨X, h144⟩ : ∃ X, (CO E F X) ∧ ((BE A X B) ∨ (BE A X C) ∨ (X = A)) := by
    have hor : (A = P) ∨ (NE A P) := Classical.byCases (fun h : A = P => Or.inl h) (fun h => Or.inr h)
    rcases hor with h85 | h100
    · obtain ⟨X, h86⟩ := «lemma:layoff» E A E A h18 h18
      have h91 : RA E A A := «lemma:ray4» E A A (Or.inr (Or.inl (show A = A by bk))) h18
      have h93 : A = X := «lemma:layoffunique» E A A X h91 (by bk) (by bk)
      have h95 : CO E F A := by have hr := (show CO E F P by bk); subst h85; exact hr
      have h96 : CO E F X := by subst h93; exact h95
      exact ⟨X, (show (CO E F X) ∧ ((BE A X B) ∨ (BE A X C) ∨ (X = A)) by bk)⟩
    · obtain ⟨X, h142⟩ : ∃ X, (CO E F X) ∧ ((BE A X B) ∨ (BE A X C) ∨ (X = A)) := by
        have hor : (A = Q) ∨ (NE A Q) := Classical.byCases (fun h : A = Q => Or.inl h) (fun h => Or.inr h)
        rcases hor with h102 | h117
        · obtain ⟨X, h103⟩ := «lemma:layoff» E A E A h18 h18
          have h108 : RA E A A := «lemma:ray4» E A A (Or.inr (Or.inl (show A = A by bk))) h18
          have h110 : A = X := «lemma:layoffunique» E A A X h108 (by bk) (by bk)
          have h112 : CO E F A := by have hr := (show CO E F Q by bk); subst h102; exact hr
          have h113 : CO E F X := by subst h110; exact h112
          exact ⟨X, (show (CO E F X) ∧ ((BE A X B) ∨ (BE A X C) ∨ (X = A)) by bk)⟩
        · have h118 : (CR P Q A B) ∨ (CR P Q A C) := «lemma:circlePasch» O A B C P Q E (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) h2 (by bk) h100 h117 h62 h69 h76 h83
          obtain ⟨X, h140⟩ : ∃ X, (CO E F X) ∧ ((BE A X B) ∨ (BE A X C) ∨ (X = A)) := by
            rcases h118 with h120 | h130
            · obtain ⟨X, h121⟩ := id h120
              have h124 : CO P X Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P X Q by bk)))))
              have h126 : CO E F X := «lemma:collinear5» P Q E F X (by bk) (by bk) (by bk) (by bk)
              exact ⟨X, (show (CO E F X) ∧ ((BE A X B) ∨ (BE A X C) ∨ (X = A)) by bk)⟩
            · obtain ⟨X, h131⟩ := id h130
              have h134 : CO P X Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P X Q by bk)))))
              have h136 : CO E F X := «lemma:collinear5» P Q E F X (by bk) (by bk) (by bk) (by bk)
              exact ⟨X, (show (CO E F X) ∧ ((BE A X B) ∨ (BE A X C) ∨ (X = A)) by bk)⟩
          exact ⟨X, h140⟩
      exact ⟨X, h142⟩
  exact ⟨X, h144⟩

end Euclid
