import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_7a
import EuclidAuto.L_9_5a
import EuclidAuto.L_9_5b
import EuclidAuto.L_collinear4
import EuclidAuto.L_ray1
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:sameside2» (E F A C B G : 𝕄) (h1 : SS E F A C) (h2 : CO A B C) (h3 : RA B F G) :
    SS E G A C := by
  obtain ⟨Q, U, V, h4⟩ := id h1
  have h11 : OS F A C Q := ⟨V, (show BE F V Q by bk), (show CO A C V by bk), (show NC A C F by bk)⟩
  have h16 : NE A C := by
    intro h13
    have h14 : CO A C F := Or.inl h13
    exact nc_co_false (show NC A C F by bk) h14
  have h17 : CO B F G := «lemma:rayimpliescollinear» B F G h3
  have h119 : OS G A C Q := by
    have hf : (¬(OS G A C Q)) → False := by
      intro h20
      have h23 : NE F G := by
        intro h21
        have h22 : OS G A C Q := by subst h21; exact h11
        exact h20 h22
      have h64 : NE B V := by
        intro h24
        have h25 : BE F B Q := by have hr := (show BE F V Q by bk); subst h24; exact hr
        have h26 : (BE B G F) ∨ (F = G) ∨ (BE B F G) := «lemma:ray1» B F G h3
        have h41 : BE G B Q := by
          rcases h26 with h28 | h32 | h37
          · have h30 : BE G B Q := «lemma:3.6a» F G B Q (by bk) h25
            exact h30
          · have h35 : BE G B Q := by
              have hf : (¬(BE G B Q)) → False := by
                intro h33
                exact (show NE F G by bk) h32
              exact Classical.byContradiction hf
            exact h35
          · have h39 : BE G B Q := «lemma:3.7a» G F B Q (by bk) h25
            exact h39
        have h62 : NC A C G := by
          have hf : (CO A C G) → False := by
            intro h42
            have h44 : CO C G B := «lemma:collinear4» A C G B h42 (by bk) h16
            have h47 : NE B G := «lemma:raystrict» B F G h3
            have h49 : CO B C F := «lemma:collinear4» G B C F (by bk) (by bk) (by bk)
            have h54 : B = C := by
              have hf : (NE B C) → False := by
                intro h50
                have h52 : CO C F A := «lemma:collinear4» B C F A h49 (by bk) h50
                exact nc_co_false (show NC A C F by bk) (show CO A C F by bk)
              exact Classical.byContradiction hf
            have h55 : CO A B G := by subst h54; exact h42
            have h58 : CO B A F := «lemma:collinear4» G B A F (by bk) (by bk) (by bk)
            have h60 : CO A C F := by have hr := (show CO A B F by bk); subst h54; exact hr
            exact nc_co_false (show NC A C F by bk) h60
          exact nc_of_not_co hf
        have h63 : OS G A C Q := ⟨B, h41, (show CO A C B by bk), h62⟩
        exact h20 h63
      have h97 : NC Q F B := by
        have hf : (CO Q F B) → False := by
          intro h65
          have h66 : CO F V Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F V Q by bk)))))
          have h70 : CO F B V := «lemma:collinear4» Q F B V h65 (by bk) (by bk)
          have h72 : CO C B V := «lemma:collinear4» A C B V (by bk) (by bk) (by bk)
          have h75 : CO V F C := «lemma:collinear4» B V F C (by bk) (by bk) h64
          have h82 : V = C := by
            have hf : (NE V C) → False := by
              intro h78
              have h79 : CO C F A := «lemma:collinear4» V C F A (by bk) (by bk) h78
              exact nc_co_false (show NC A C F by bk) (show CO A C F by bk)
            exact Classical.byContradiction hf
          have h84 : NE A V := by subst h82; exact h16
          have h89 : CO A B V := «lemma:collinear4» C A B V (by bk) (by bk) (by bk)
          have h91 : CO V F A := «lemma:collinear4» B V F A (by bk) (by bk) h64
          have h94 : CO A F C := «lemma:collinear4» V A F C (by bk) (by bk) (by bk)
          exact nc_co_false (show NC A C F by bk) (show CO A C F by bk)
        exact nc_of_not_co hf
      have h98 : (BE B G F) ∨ (F = G) ∨ (BE B F G) := «lemma:ray1» B F G h3
      have h118 : OS G A C Q := by
        rcases h98 with h100 | h103 | h106
        · have h101 : OS G A C Q := «lemma:9.5b» F A C Q B G h11 h100 h97 (by bk)
          exact h101
        · have h104 : OS G A C Q := by subst h103; exact h11
          exact h104
        · have h115 : NC B G Q := by
            have hf : (CO B G Q) → False := by
              intro h107
              have h112 : CO B F Q := «lemma:collinear4» G B F Q (by bk) (by bk) (by bk)
              exact nc_co_false (show NC Q F B by bk) (show CO Q F B by bk)
            exact nc_of_not_co hf
          have h116 : OS G A C Q := «lemma:9.5a» F A C Q B G h11 h106 h115 (by bk)
          exact h116
      exact h20 h118
    exact Classical.byContradiction hf
  obtain ⟨H, h120⟩ := id h119
  have h124 : SS E G A C := ⟨Q, U, H, (show CO A C U by bk), (show CO A C H by bk), (show BE E U Q by bk), (show BE G H Q by bk), (show NC A C E by bk), (show NC A C G by bk)⟩
  exact h124

end Euclid
