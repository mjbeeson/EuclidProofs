import EuclidAuto.Basic
import EuclidAuto.L_3_7a
import EuclidAuto.L_angleordertransitive
import EuclidAuto.L_collinear4
import EuclidAuto.L_extension
import EuclidAuto.L_layoffunique
import EuclidAuto.L_ray3
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.L_sameside2
import EuclidAuto.Prop07
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angletrichotomy» (A B C D E F : 𝕄) (h1 : AO A B C D E F) :
    ¬(AO D E F A B C) := by
  have h132 : ¬(AO D E F A B C) := by
    intro h2
    have h3 : AO A B C A B C := «lemma:angleordertransitive» A B C D E F A B C h1 h2
    obtain ⟨G, H, J, h4⟩ := id h3
    obtain ⟨U, V, u, v, h9⟩ := (show EA A B C A B H by bk)
    have h20 : NE A B := by
      intro h18
      have h19 : CO A B C := Or.inl h18
      exact nc_co_false (show NC A B C by bk) h19
    have h21 : U = u := «lemma:layoffunique» B A U u (by bk) (by bk) (by bk)
    have h22 : EE U V U v := by have hr := (show EE U V u v by bk); subst h21; exact hr
    have h23 : CO B A G := «lemma:rayimpliescollinear» B A G (by bk)
    obtain ⟨P, h26⟩ := «lemma:extension» H G H G (by bk) (by bk)
    have h35 : NC B A J := by
      have hf : (CO B A J) → False := by
        intro h27
        have h28 : CO B C J := «lemma:rayimpliescollinear» B C J (by bk)
        have h31 : NE B J := «lemma:raystrict» B C J (by bk)
        have h33 : CO B A C := «lemma:collinear4» J B A C (by bk) (by bk) (by bk)
        exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
      exact nc_of_not_co hf
    have h67 : NC B U H := by
      have hf : (CO B U H) → False := by
        intro h36
        have h37 : CO B A U := «lemma:rayimpliescollinear» B A U (by bk)
        have h40 : NE B U := «lemma:raystrict» B A U (by bk)
        have h42 : CO B A H := «lemma:collinear4» U B A H (by bk) (by bk) (by bk)
        have h46 : CO B G H := «lemma:collinear4» A B G H (by bk) (by bk) h20
        have h48 : CO G H J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G H J by bk)))))
        have h50 : CO H B J := «lemma:collinear4» G H B J (by bk) h48 (by bk)
        have h55 : H = B := by
          have hf : (NE H B) → False := by
            intro h52
            have h53 : CO B J A := «lemma:collinear4» H B J A h50 (by bk) h52
            exact nc_co_false h35 (show CO B A J by bk)
          exact Classical.byContradiction hf
        have h56 : BE G B J := by have hr := (show BE G H J by bk); subst h55; exact hr
        have h57 : CO G B J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h56))))
        have h60 : NE B G := «lemma:raystrict» B A G (by bk)
        have h61 : CO G J A := «lemma:collinear4» B G J A (by bk) (by bk) h60
        have h64 : CO J A B := «lemma:collinear4» G J A B h61 (by bk) (by bk)
        exact nc_co_false (show NC B A J by bk) (show CO B A J by bk)
      exact nc_of_not_co hf
    have h70 : RA B G U := «lemma:ray3» B A G U (by bk) (by bk)
    have h71 : CO B G U := «lemma:rayimpliescollinear» B G U h70
    have h75 : BE J G P := «lemma:3.7a» J H G P (by bk) (by bk)
    have h92 : NC B U J := by
      have hf : (CO B U J) → False := by
        intro h77
        have h78 : CO B C J := «lemma:rayimpliescollinear» B C J (by bk)
        have h80 : CO B A U := «lemma:rayimpliescollinear» B A U (by bk)
        have h83 : NE B U := «lemma:raystrict» B G U h70
        have h85 : CO B A J := «lemma:collinear4» U B A J (by bk) (by bk) (by bk)
        have h88 : NE B J := «lemma:raystrict» B C J (by bk)
        have h90 : CO B C A := «lemma:collinear4» J B C A (by bk) (by bk) (by bk)
        exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
      exact nc_of_not_co hf
    have h93 : SS J H B U := ⟨P, G, G, (show CO B U G by bk), (show CO B U G by bk), h75, (show BE H G P by bk), h92, (show NC B U H by bk)⟩
    have h95 : RA B J V := «lemma:ray3» B C J V (by bk) (by bk)
    have h97 : CO B B U := Or.inl (show B = B by bk)
    have h98 : SS H V B U := «lemma:sameside2» H J B U B V (by bk) h97 h95
    have h100 : SS V v B U := «lemma:sameside2» V H B U B v (by bk) h97 (by bk)
    have h101 : NE B U := «lemma:raystrict» B G U h70
    have h104 : V = v := «proposition:07» B U V v h101 (by bk) (by bk) h100
    have h105 : RA B H V := by have hr := (show RA B H v by bk); subst h104; exact hr
    have h106 : CO B H V := «lemma:rayimpliescollinear» B H V h105
    have h107 : CO B J V := «lemma:rayimpliescollinear» B J V h95
    have h110 : NE B V := «lemma:raystrict» B H V h105
    have h112 : CO B J H := «lemma:collinear4» V B J H (by bk) (by bk) (by bk)
    have h113 : CO G H J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G H J by bk)))))
    have h118 : CO J B G := «lemma:collinear4» H J B G (by bk) (by bk) (by bk)
    have h119 : CO B C J := «lemma:rayimpliescollinear» B C J (by bk)
    have h121 : NE B J := «lemma:raystrict» B C J (by bk)
    have h123 : CO B G C := «lemma:collinear4» J B G C h118 (by bk) (by bk)
    have h125 : CO B A G := «lemma:rayimpliescollinear» B A G (by bk)
    have h127 : NE B G := «lemma:raystrict» B A G (by bk)
    have h129 : CO B C A := «lemma:collinear4» G B C A (by bk) (by bk) (by bk)
    exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
  exact h132

end Euclid
