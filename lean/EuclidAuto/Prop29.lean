import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_angletrichotomy2
import EuclidAuto.L_collinear4
import EuclidAuto.L_crossbar2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray4
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.L_supplementinequality
import EuclidAuto.L_supplements
import EuclidAuto.L_supplementsymmetric
import EuclidAuto.Prop15
import EuclidAuto.Prop31
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:29» (A B C D G H E : 𝕄) (h1 : PR A B C D) (h2 : BE A G B) (h3 : BE C H D) (h4 : BE E G H) (h5 : OS A G H D) :
    (EA A G H G H D) ∧ (EA E G B G H D) ∧ (RT B G H G H D) := by
  have h6 : CO C H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  obtain ⟨R, h10⟩ := id h5
  have h11 : OS D G H A := «lemma:oppositesidesymmetric» A G H D h5
  obtain ⟨v1_X, h12'⟩ := id h11
  have h12 : NC G H D := h12'.2.2
  have h16 : CO D H H := Or.inr (Or.inr (Or.inl (show H = H by bk)))
  have h18 : NC C H G := «lemma:NChelper» D H G C H (by bk) (by bk) h16 (by bk)
  have h20 : CO C H C := Or.inr (Or.inl (show C = C by bk))
  have h23 : NC C D G := «lemma:NChelper» C H G C D h18 h20 (by bk) (by bk)
  obtain ⟨P, Q, S, h24⟩ := «proposition:31» C H D G h3 h23
  obtain ⟨v2_U, v3_V, v4_u, v5_v, v6_X, h33'⟩ := (show PR A B C D by bk)
  have h33 : ¬(ME A B C D) := h33'.2.2.2.2.2.2.2.2.1
  have h37 : RA G P P := «lemma:ray4» G P P (Or.inr (Or.inl (show P = P by bk))) (by bk)
  have h40 : CO G S H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G S H by bk)))))
  have h45 : NC P G H := «lemma:equalanglesNC» G H D P G H (by bk)
  have h47 : SS A P G H := ⟨D, R, S, (show CO G H R by bk), (show CO G H S by bk), (show BE A R D by bk), (show BE P S D by bk), (show NC G H A by bk), (show NC G H P by bk)⟩
  have h50 : RA G H H := «lemma:ray4» G H H (Or.inr (Or.inl (show H = H by bk))) (by bk)
  have h84 : ¬(AO H G A H G P) := by
    intro h52
    obtain ⟨M, h53⟩ := «lemma:crossbar2» H G A P H P h52 h47 h50 (by bk)
    obtain ⟨K, h60⟩ := «postulate:Euclid5» P S D G H M (by bk) (by bk) (by bk) (by bk) (by bk) h12
    have h63 : CO G A M := «lemma:rayimpliescollinear» G A M (by bk)
    have h64 : CO G M K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G M K by bk)))))
    have h67 : NE G M := «lemma:raystrict» G A M (by bk)
    have h69 : CO G A K := «lemma:collinear4» M G A K (by bk) (by bk) (by bk)
    have h70 : CO A G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
    have h76 : CO A B K := «lemma:collinear4» G A B K (by bk) (by bk) (by bk)
    have h77 : CO H D K := Or.inr (Or.inr (Or.inr (Or.inl (show BE D H K by bk))))
    have h80 : CO D K C := «lemma:collinear4» H D K C h77 (by bk) (by bk)
    have h83 : ME A B C D := ⟨K, (show NE A B by bk), (show NE C D by bk), h76, (show CO C D K by bk)⟩
    exact h33 h83
  have h183 : ¬(AO H G P H G A) := by
    intro h86
    have h89 : AO P G H H G A := «lemma:angleorderrespectscongruence2» H G P H G A P G H h86 (by bk)
    have h93 : NC H G A := by
      have hf : (CO H G A) → False := by
        intro h90
        exact nc_co_false (show NC G H A by bk) (show CO G H A by bk)
      exact nc_of_not_co hf
    have h96 : AO P G H A G H := «lemma:angleorderrespectscongruence» P G H H G A A G H h89 (by bk)
    have h99 : RA G H H := «lemma:ray4» G H H (Or.inr (Or.inl (show H = H by bk))) (by bk)
    have h101 : SU P G H H Q := ⟨h99, (show BE P G Q by bk)⟩
    have h105 : RA H G G := «lemma:ray4» H G G (Or.inr (Or.inl (show G = G by bk))) (by bk)
    have h106 : SU D H G G C := ⟨h105, (show BE D H C by bk)⟩
    have h109 : EA P G H D H G := «lemma:equalanglestransitive» P G H G H D D H G (by bk) (by bk)
    have h110 : EA H G Q G H C := «lemma:supplements» P G H D H G H Q G C h109 h101 h106
    have h111 : SU A G H H B := ⟨h99, h2⟩
    have h112 : AO H G B H G Q := «lemma:supplementinequality» A G H H B P G H H Q h111 h101 h96
    have h115 : CO G H G := Or.inr (Or.inl (show G = G by bk))
    have h124 : NC G H B := by
      have hf : (CO G H B) → False := by
        intro h116
        have h117 : CO A G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
        have h122 : CO G A H := «lemma:collinear4» B G A H (by bk) (by bk) (by bk)
        exact nc_co_false h93 (show CO H G A by bk)
      exact nc_of_not_co hf
    have h125 : OS B G H A := ⟨G, (show BE B G A by bk), h115, h124⟩
    have h126 : OS A G H B := «lemma:oppositesidesymmetric» B G H A h125
    have h127 : SS A P G H := ⟨D, R, S, (show CO G H R by bk), (show CO G H S by bk), (show BE A R D by bk), (show BE P S D by bk), (show NC G H A by bk), (show NC G H P by bk)⟩
    have h129 : OS P G H B := «lemma:planeseparation» P A G H B (by bk) h126
    obtain ⟨L, h130⟩ := id h129
    have h135 : NC H G Q := «lemma:equalanglesNC» G H C H G Q (by bk)
    have h138 : NC G H Q := by
      have hf : (CO G H Q) → False := by
        intro h136
        exact nc_co_false h135 (show CO H G Q by bk)
      exact nc_of_not_co hf
    have h141 : SS B Q G H := ⟨P, L, G, (show CO G H L by bk), h115, (show BE B L P by bk), (show BE Q G P by bk), (show NC G H B by bk), h138⟩
    have h148 : RA G Q Q := «lemma:ray4» G Q Q (Or.inr (Or.inl (show Q = Q by bk))) (by bk)
    obtain ⟨M, h149⟩ := «lemma:crossbar2» H G B Q H Q (by bk) (by bk) (by bk) h148
    obtain ⟨K, h158⟩ := «postulate:Euclid5» Q S C G H M (by bk) (by bk) (by bk) (by bk) (by bk) (by bk)
    have h161 : CO G B M := «lemma:rayimpliescollinear» G B M (by bk)
    have h162 : CO G M K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G M K by bk)))))
    have h165 : NE G M := «lemma:raystrict» G B M (by bk)
    have h167 : CO G B K := «lemma:collinear4» M G B K (by bk) (by bk) (by bk)
    have h168 : CO B G A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B G A by bk)))))
    have h174 : CO B A K := «lemma:collinear4» G B A K (by bk) (by bk) (by bk)
    have h176 : CO H C K := Or.inr (Or.inr (Or.inr (Or.inl (show BE C H K by bk))))
    have h179 : CO C K D := «lemma:collinear4» H C K D h176 (by bk) (by bk)
    have h182 : ME A B C D := ⟨K, (show NE A B by bk), (show NE C D by bk), (show CO A B K by bk), (show CO C D K by bk)⟩
    exact h33 h182
  have h186 : NC H G P := by
    have hf : (CO H G P) → False := by
      intro h184
      exact nc_co_false (show NC G H P by bk) (show CO G H P by bk)
    exact nc_of_not_co hf
  have h190 : NC H G A := by
    have hf : (CO H G A) → False := by
      intro h187
      obtain ⟨v7_X, h189'⟩ := id h5
      have h189 : NC G H A := h189'.2.2
      exact nc_co_false h189 (show CO G H A by bk)
    exact nc_of_not_co hf
  have h194 : EA H G A H G P := by
    have hf : (¬(EA H G A H G P)) → False := by
      intro h191
      have h192 : AO H G A H G P := «lemma:angletrichotomy2» H G A H G P h190 h186 h191 h183
      exact (show ¬(AO H G A H G P) by bk) h192
    exact Classical.byContradiction hf
  have h197 : EA H G P G H D := «lemma:equalanglestransitive» H G P P G H G H D (by bk) (by bk)
  have h199 : EA H G P D H G := «lemma:equalanglestransitive» H G P G H D D H G h197 (by bk)
  have h200 : EA H G A D H G := «lemma:equalanglestransitive» H G A H G P D H G h194 h199
  have h204 : NC A G H := by
    have hf : (CO A G H) → False := by
      intro h201
      exact nc_co_false (show NC G H A by bk) (show CO G H A by bk)
    exact nc_of_not_co hf
  have h206 : EA A G H D H G := «lemma:equalanglestransitive» A G H H G A D H G (by bk) h200
  have h207 : NC D H G := «lemma:equalanglesNC» A G H D H G h206
  have h209 : EA A G H G H D := «lemma:equalanglestransitive» A G H D H G G H D h206 (by bk)
  have h214 : EA A G H E G B := («proposition:15» A G B H E (by bk) (by bk) (by bk)).1
  have h216 : EA E G B G H D := «lemma:equalanglestransitive» E G B A G H G H D (by bk) h209
  have h219 : RA G H H := «lemma:ray4» G H H (Or.inr (Or.inl (show H = H by bk))) (by bk)
  have h220 : SU A G H H B := ⟨h219, (show BE A G B by bk)⟩
  have h229 : NC B G H := by
    have hf : (CO B G H) → False := by
      intro h221
      have h222 : CO A G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A G B by bk)))))
      have h226 : CO G H A := «lemma:collinear4» B G H A h221 (by bk) (by bk)
      exact nc_co_false (show NC A G H by bk) (show CO A G H by bk)
    exact nc_of_not_co hf
  have h233 : EA G H D H G A := «lemma:equalanglestransitive» G H D A G H H G A (by bk) (by bk)
  have h234 : SU B G H H A := «lemma:supplementsymmetric» A G H H B h220
  have h235 : RT B G H G H D := ⟨B, G, A, H, H, h234, (show EA B G H B G H by bk), h233⟩
  exact (show (EA A G H G H D) ∧ (EA E G B G H D) ∧ (RT B G H G H D) by bk)

end Euclid
