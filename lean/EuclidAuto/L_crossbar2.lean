import EuclidAuto.Basic
import EuclidAuto.L_angledistinct
import EuclidAuto.L_collinear4
import EuclidAuto.L_crossbar
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_layoff
import EuclidAuto.L_ray3
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.L_sameside2
import EuclidAuto.Prop04
import EuclidAuto.Prop07
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:crossbar2» (H G A P S T : 𝕄) (h1 : AO H G A H G P) (h2 : SS A P G H) (h3 : RA G H S) (h4 : RA G P T) :
    ∃ X, (BE T X S) ∧ (RA G A X) := by
  obtain ⟨v1_X, v2_U, v3_V, h5'⟩ := id h2
  have h5 : NC G H P := h5'.2.2.2.2.2
  obtain ⟨L, K, J, h6⟩ := id h1
  have h11 : NC H G K := «lemma:equalanglesNC» H G A H G K (by bk)
  have h25 : NC L G J := by
    have hf : (CO L G J) → False := by
      intro h12
      have h13 : CO G H L := «lemma:rayimpliescollinear» G H L (by bk)
      have h14 : CO G P J := «lemma:rayimpliescollinear» G P J (by bk)
      have h16 : NE G L := «lemma:raystrict» G H L (by bk)
      have h18 : CO G J H := «lemma:collinear4» L G J H h12 (by bk) (by bk)
      have h21 : NE G J := «lemma:raystrict» G P J (by bk)
      have h23 : CO G H P := «lemma:collinear4» J G H P (by bk) (by bk) (by bk)
      exact nc_co_false (show NC G H P by bk) h23
    exact nc_of_not_co hf
  have h26 : TR L G J := h25
  have h29 : RA G J T := «lemma:ray3» G P J T (by bk) (by bk)
  have h30 : RA G L S := «lemma:ray3» G H L S (by bk) h3
  obtain ⟨M, h31⟩ := «lemma:crossbar» L G J K S T h26 (by bk) h30 h29
  have h36 : NE G A := («lemma:angledistinct» H G A H G K (by bk)).2.1
  have h37 : NE G M := «lemma:raystrict» G K M (by bk)
  obtain ⟨N, h38⟩ := «lemma:layoff» G A G M h36 h37
  have h43 : NE G H := by
    intro h41
    have h42 : CO G H P := Or.inl h41
    exact nc_co_false h5 h42
  have h44 : RA G H H := «lemma:ray4» G H H (Or.inr (Or.inl (show H = H by bk))) h43
  have h54 : NC H G M := by
    have hf : (CO H G M) → False := by
      intro h45
      have h46 : CO G K M := «lemma:rayimpliescollinear» G K M (by bk)
      have h49 : NE G M := «lemma:raystrict» G K M (by bk)
      have h51 : CO G K H := «lemma:collinear4» M G K H (by bk) (by bk) (by bk)
      exact nc_co_false (show NC H G K by bk) (show CO H G K by bk)
    exact nc_of_not_co hf
  have h56 : RA G M K := «lemma:ray5» G K M (by bk)
  have h57 : EA H G M H G K := «lemma:equalangleshelper» H G M H G M H K (by bk) h44 h56
  have h58 : EA H G M H G A := «lemma:equalanglestransitive» H G M H G K H G A h57 (by bk)
  have h59 : NC H G A := «lemma:equalanglesNC» H G M H G A h58
  have h61 : EA H G A H G N := «lemma:equalangleshelper» H G A H G A H N (by bk) h44 (by bk)
  have h62 : EA H G M H G N := «lemma:equalanglestransitive» H G M H G A H G N h58 h61
  have h66 : EE H N H M := («proposition:04» G H G H N M (by bk) (by bk) (by bk)).1
  have h70 : CO G G H := Or.inl (show G = G by bk)
  have h71 : SS A T G H := «lemma:sameside2» A P G H G T (by bk) h70 (by bk)
  have h74 : RA S M T := «lemma:ray4» S T M (Or.inr (Or.inr ((show BE S M T by bk)))) (by bk)
  have h75 : RA S T M := «lemma:ray5» S M T h74
  have h76 : CO G H S := «lemma:rayimpliescollinear» G H S h3
  have h78 : SS A M G H := «lemma:sameside2» A T G H S M h71 (by bk) h75
  have h81 : SS M N G H := «lemma:sameside2» M A G H G N (by bk) h70 (by bk)
  have h87 : M = N := «proposition:07» G H M N (by bk) (by bk) (by bk) h81
  have h89 : RA G A M := by have hr := (show RA G A N by bk); subst h87; exact hr
  exact ⟨M, (show (BE T M S) ∧ (RA G A M) by bk)⟩

end Euclid
