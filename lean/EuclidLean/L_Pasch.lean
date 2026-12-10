import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_circlePasch
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_layoffunique
import EuclidLean.L_ray4
import EuclidLean.PropIII_02
import EuclidLean.PropIV_5

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:Pasch» (A B C E F : 𝕄) (h1 : TR A B C) (h2 : BE B E C) (h3 : NC B C F) :
    ∃ X, (CO E F X) ∧ ((BE A X B) ∨ (BE A X C) ∨ (X = A)) := by
  have h4 : NC A B C := h1
  have h5 : NE A B := («lemma:NCdistinct» A B C h4).1
  have h6 : NE A C := («lemma:NCdistinct» A B C h4).2.2.1
  have h7 : NE B C := («lemma:NCdistinct» B C F h3).1
  have h8 : NC B C A := («lemma:NCorder» A B C h4).2.1
  have h9 : CO B C E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h2)))))
  have h13 : NE E F := by
    intro h10
    have h11 : F = E := «lemma:equalitysymmetric» E F h10
    have h12 : CO B C F := by subst h10; exact h9
    exact nc_co_false h3 h12
  have h14 : NE F E := «lemma:inequalitysymmetric» E F h13
  have h18 : NE E A := by
    intro h15
    have h16 : A = E := «lemma:equalitysymmetric» E A h15
    have h17 : CO B C A := by subst h15; exact h9
    exact nc_co_false h8 h17
  obtain ⟨O, J, h19⟩ := «proposition:IV.5» A B C h4
  have h20 : CI J O O A := h19.1
  have h21 : ON B J := h19.2.1
  have h22 : ON C J := h19.2.2.1
  have h23 : EE O A O B := h19.2.2.2.1
  have h24 : EE O A O C := h19.2.2.2.2
  have h31 : NE O A := by
    intro h25
    have h26 : A = O := «lemma:equalitysymmetric» O A h25
    have h27 : EE O B O A := «lemma:congruencesymmetric» O A O B h23
    have h28 : EE A B A A := by subst h25; exact h27
    have h29 : NE A A := «axiom:nocollapse» A B A A h5 h28
    have h30 : A = A := «cn:equalityreflexive» A
    exact h29 h30
  have h32 : EE O A O A := «cn:congruencereflexive» O A
  have h33 : ON A J := ⟨O, A, O, h20, h32, h31⟩
  have h34 : IC E J := «proposition:III.02» J O O A B C E h20 h21 h22 h2
  obtain ⟨P, Q, h35⟩ := «postulate:line-circle» J O O A E F h20 h34 h14
  have h36 : CO F E P := h35.1
  have h37 : BE F E Q := h35.2.1
  have h38 : ON P J := h35.2.2.1
  have h39 : ON Q J := h35.2.2.2.1
  have h40 : BE P E Q := h35.2.2.2.2
  have h41 : EE O P O A := «axiom:circle-center-radius» J O O A P h20 h38
  have h42 : EE O Q O A := «axiom:circle-center-radius» J O O A Q h20 h39
  have h43 : EE O A O P := «lemma:congruencesymmetric» O P O A h41
  have h44 : EE O A O Q := «lemma:congruencesymmetric» O Q O A h42
  have h45 : NE P Q := («lemma:betweennotequal» P E Q h40).2.2
  have h46 : CO P E Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h40))))
  have h47 : CO P Q E := («lemma:collinearorder» P E Q h46).2.2.2.1
  have h48 : CO E F P := («lemma:collinearorder» F E P h36).1
  have h49 : CO F E Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h37))))
  have h50 : CO E F Q := («lemma:collinearorder» F E Q h49).1
  have h51 : CO F P Q := «lemma:collinear4» E F P Q h48 h50 h13
  have h52 : CO P Q F := («lemma:collinearorder» F P Q h51).2.1
  have h53 : NE B E := («lemma:betweennotequal» B E C h2).2.1
  have h54 : NE E B := «lemma:inequalitysymmetric» B E h53
  have h55 : NE E C := («lemma:betweennotequal» B E C h2).1
  have h62 : NE P B := by
    intro h56
    have h57 : CO E F B := by subst h56; exact h48
    have h58 : CO E B F := («lemma:collinearorder» E F B h57).2.2.2.1
    have h59 : CO E B C := («lemma:collinearorder» B C E h9).2.2.1
    have h60 : CO B F C := «lemma:collinear4» E B F C h58 h59 h54
    have h61 : CO B C F := («lemma:collinearorder» B F C h60).2.2.2.1
    exact nc_co_false h3 h61
  have h69 : NE P C := by
    intro h63
    have h64 : CO E F C := by subst h63; exact h48
    have h65 : CO E C F := («lemma:collinearorder» E F C h64).2.2.2.1
    have h66 : CO E C B := («lemma:collinearorder» B C E h9).2.2.2.2
    have h67 : CO C F B := «lemma:collinear4» E C F B h65 h66 h55
    have h68 : CO B C F := («lemma:collinearorder» C F B h67).2.2.1
    exact nc_co_false h3 h68
  have h76 : NE Q B := by
    intro h70
    have h71 : CO E F B := by subst h70; exact h50
    have h72 : CO E B F := («lemma:collinearorder» E F B h71).2.2.2.1
    have h73 : CO E B C := («lemma:collinearorder» B C E h9).2.2.1
    have h74 : CO B F C := «lemma:collinear4» E B F C h72 h73 h54
    have h75 : CO B C F := («lemma:collinearorder» B F C h74).2.2.2.1
    exact nc_co_false h3 h75
  have h83 : NE Q C := by
    intro h77
    have h78 : CO E F C := by subst h77; exact h50
    have h79 : CO E C F := («lemma:collinearorder» E F C h78).2.2.2.1
    have h80 : CO E C B := («lemma:collinearorder» B C E h9).2.2.2.2
    have h81 : CO C F B := «lemma:collinear4» E C F B h79 h80 h55
    have h82 : CO B C F := («lemma:collinearorder» C F B h81).2.2.1
    exact nc_co_false h3 h82
  obtain ⟨X, h144⟩ : ∃ X, (CO E F X) ∧ ((BE A X B) ∨ (BE A X C) ∨ (X = A)) := by
    have hor : (A = P) ∨ (NE A P) := Classical.byCases (fun h : A = P => Or.inl h) (fun h => Or.inr h)
    rcases hor with h85 | h100
    · obtain ⟨X, h86⟩ := «lemma:layoff» E A E A h18 h18
      have h87 : RA E A X := h86.1
      have h88 : EE E X E A := h86.2
      have h89 : A = A := «cn:equalityreflexive» A
      have h90 : (BE E A A) ∨ (A = A) ∨ (BE E A A) := Or.inr (Or.inl h89)
      have h91 : RA E A A := «lemma:ray4» E A A (Or.inr (Or.inl h89)) h18
      have h92 : EE E A E X := «lemma:congruencesymmetric» E X E A h88
      have h93 : A = X := «lemma:layoffunique» E A A X h91 h87 h92
      have h94 : X = A := «lemma:equalitysymmetric» A X h93
      have h95 : CO E F A := by subst h85; exact h48
      have h96 : CO E F X := by subst h93; exact h95
      have h97 : (BE A X B) ∨ (BE A X C) ∨ (X = A) := Or.inr (Or.inr (h94))
      have h98 : (CO E F X) ∧ ((BE A X B) ∨ (BE A X C) ∨ (X = A)) := ⟨h96, h97⟩
      exact ⟨X, h98⟩
    · obtain ⟨X, h142⟩ : ∃ X, (CO E F X) ∧ ((BE A X B) ∨ (BE A X C) ∨ (X = A)) := by
        have hor : (A = Q) ∨ (NE A Q) := Classical.byCases (fun h : A = Q => Or.inl h) (fun h => Or.inr h)
        rcases hor with h102 | h117
        · obtain ⟨X, h103⟩ := «lemma:layoff» E A E A h18 h18
          have h104 : RA E A X := h103.1
          have h105 : EE E X E A := h103.2
          have h106 : A = A := «cn:equalityreflexive» A
          have h107 : (BE E A A) ∨ (A = A) ∨ (BE E A A) := Or.inr (Or.inl h106)
          have h108 : RA E A A := «lemma:ray4» E A A (Or.inr (Or.inl h106)) h18
          have h109 : EE E A E X := «lemma:congruencesymmetric» E X E A h105
          have h110 : A = X := «lemma:layoffunique» E A A X h108 h104 h109
          have h111 : X = A := «lemma:equalitysymmetric» A X h110
          have h112 : CO E F A := by subst h102; exact h50
          have h113 : CO E F X := by subst h110; exact h112
          have h114 : (BE A X B) ∨ (BE A X C) ∨ (X = A) := Or.inr (Or.inr (h111))
          have h115 : (CO E F X) ∧ ((BE A X B) ∨ (BE A X C) ∨ (X = A)) := ⟨h113, h114⟩
          exact ⟨X, h115⟩
        · have h118 : (CR P Q A B) ∨ (CR P Q A C) := «lemma:circlePasch» O A B C P Q E h23 h24 h43 h44 h5 h6 h7 h45 h2 h40 h100 h117 h62 h69 h76 h83
          obtain ⟨X, h140⟩ : ∃ X, (CO E F X) ∧ ((BE A X B) ∨ (BE A X C) ∨ (X = A)) := by
            rcases h118 with h120 | h130
            · obtain ⟨X, h121⟩ := id h120
              have h122 : BE P X Q := h121.1
              have h123 : BE A X B := h121.2
              have h124 : CO P X Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h122))))
              have h125 : CO P Q X := («lemma:collinearorder» P X Q h124).2.2.2.1
              have h126 : CO E F X := «lemma:collinear5» P Q E F X h45 h47 h52 h125
              have h127 : (BE A X B) ∨ (BE A X C) ∨ (X = A) := Or.inl h123
              have h128 : (CO E F X) ∧ ((BE A X B) ∨ (BE A X C) ∨ (X = A)) := ⟨h126, h127⟩
              exact ⟨X, h128⟩
            · obtain ⟨X, h131⟩ := id h130
              have h132 : BE P X Q := h131.1
              have h133 : BE A X C := h131.2
              have h134 : CO P X Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h132))))
              have h135 : CO P Q X := («lemma:collinearorder» P X Q h134).2.2.2.1
              have h136 : CO E F X := «lemma:collinear5» P Q E F X h45 h47 h52 h135
              have h137 : (BE A X B) ∨ (BE A X C) ∨ (X = A) := Or.inr (Or.inl h133)
              have h138 : (CO E F X) ∧ ((BE A X B) ∨ (BE A X C) ∨ (X = A)) := ⟨h136, h137⟩
              exact ⟨X, h138⟩
          exact ⟨X, h140⟩
      exact ⟨X, h142⟩
  exact ⟨X, h144⟩

end Euclid
