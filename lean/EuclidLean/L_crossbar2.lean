import EuclidLean.Basic
import EuclidLean.L_angledistinct
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_crossbar
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_ray3
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.L_sameside2
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop04
import EuclidLean.Prop07

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:crossbar2» (H G A P S T : 𝕄) (h1 : AO H G A H G P) (h2 : SS A P G H) (h3 : RA G H S) (h4 : RA G P T) :
    ∃ X, (BE T X S) ∧ (RA G A X) := by
  obtain ⟨v1_X, v2_U, v3_V, h5'⟩ := id h2
  have h5 : NC G H P := h5'.2.2.2.2.2
  obtain ⟨L, K, J, h6⟩ := id h1
  have h7 : BE L K J := h6.1
  have h8 : RA G H L := h6.2.1
  have h9 : RA G P J := h6.2.2.1
  have h10 : EA H G A H G K := h6.2.2.2
  have h11 : NC H G K := «lemma:equalanglesNC» H G A H G K h10
  have h25 : NC L G J := by
    have hf : (CO L G J) → False := by
      intro h12
      have h13 : CO G H L := «lemma:rayimpliescollinear» G H L h8
      have h14 : CO G P J := «lemma:rayimpliescollinear» G P J h9
      have h15 : CO L G H := («lemma:collinearorder» G H L h13).2.2.1
      have h16 : NE G L := «lemma:raystrict» G H L h8
      have h17 : NE L G := «lemma:inequalitysymmetric» G L h16
      have h18 : CO G J H := «lemma:collinear4» L G J H h12 h15 h17
      have h19 : CO J G H := («lemma:collinearorder» G J H h18).1
      have h20 : CO J G P := («lemma:collinearorder» G P J h14).2.2.1
      have h21 : NE G J := «lemma:raystrict» G P J h9
      have h22 : NE J G := «lemma:inequalitysymmetric» G J h21
      have h23 : CO G H P := «lemma:collinear4» J G H P h19 h20 h22
      have h24 : NC G H P := h5
      exact nc_co_false h24 h23
    exact nc_of_not_co hf
  have h26 : TR L G J := h25
  have h27 : RA G P T := h4
  have h28 : RA G P J := h6.2.2.1
  have h29 : RA G J T := «lemma:ray3» G P J T h28 h27
  have h30 : RA G L S := «lemma:ray3» G H L S h8 h3
  obtain ⟨M, h31⟩ := «lemma:crossbar» L G J K S T h26 h7 h30 h29
  have h32 : RA G K M := h31.1
  have h33 : BE S M T := h31.2
  have h34 : BE T M S := «axiom:betweennesssymmetry» S M T h33
  have h35 : EA H G K H G A := «lemma:equalanglessymmetric» H G A H G K h10
  have h36 : NE G A := («lemma:angledistinct» H G A H G K h10).2.1
  have h37 : NE G M := «lemma:raystrict» G K M h32
  obtain ⟨N, h38⟩ := «lemma:layoff» G A G M h36 h37
  have h39 : RA G A N := h38.1
  have h40 : H = H := «cn:equalityreflexive» H
  have h43 : NE G H := by
    intro h41
    have h42 : CO G H P := Or.inl h41
    exact nc_co_false h5 h42
  have h44 : RA G H H := «lemma:ray4» G H H (Or.inr (Or.inl h40)) h43
  have h54 : NC H G M := by
    have hf : (CO H G M) → False := by
      intro h45
      have h46 : CO G K M := «lemma:rayimpliescollinear» G K M h32
      have h47 : CO M G K := («lemma:collinearorder» G K M h46).2.2.1
      have h48 : CO M G H := («lemma:collinearorder» H G M h45).2.2.2.2
      have h49 : NE G M := «lemma:raystrict» G K M h32
      have h50 : NE M G := «lemma:inequalitysymmetric» G M h49
      have h51 : CO G K H := «lemma:collinear4» M G K H h47 h48 h50
      have h52 : CO H G K := («lemma:collinearorder» G K H h51).2.2.1
      have h53 : NC H G K := h11
      exact nc_co_false h53 h52
    exact nc_of_not_co hf
  have h55 : EA H G M H G M := «lemma:equalanglesreflexive» H G M h54
  have h56 : RA G M K := «lemma:ray5» G K M h32
  have h57 : EA H G M H G K := «lemma:equalangleshelper» H G M H G M H K h55 h44 h56
  have h58 : EA H G M H G A := «lemma:equalanglestransitive» H G M H G K H G A h57 h35
  have h59 : NC H G A := «lemma:equalanglesNC» H G M H G A h58
  have h60 : EA H G A H G A := «lemma:equalanglesreflexive» H G A h59
  have h61 : EA H G A H G N := «lemma:equalangleshelper» H G A H G A H N h60 h44 h39
  have h62 : EA H G M H G N := «lemma:equalanglestransitive» H G M H G A H G N h58 h61
  have h63 : EA H G N H G M := «lemma:equalanglessymmetric» H G M H G N h62
  have h64 : EE G N G M := h38.2
  have h65 : EE G H G H := «cn:congruencereflexive» G H
  have h66 : EE H N H M := («proposition:04» G H G H N M h65 h64 h63).1
  have h67 : SS A P G H := h2
  have h68 : RA G P T := h4
  have h69 : G = G := «cn:equalityreflexive» G
  have h70 : CO G G H := Or.inl h69
  have h71 : SS A T G H := «lemma:sameside2» A P G H G T h67 h70 h68
  have h72 : BE S M T := h31.2
  have h73 : NE S M := («lemma:betweennotequal» S M T h72).2.1
  have h74 : RA S M T := «lemma:ray4» S T M (Or.inr (Or.inr (h72))) h73
  have h75 : RA S T M := «lemma:ray5» S M T h74
  have h76 : CO G H S := «lemma:rayimpliescollinear» G H S h3
  have h77 : CO G S H := («lemma:collinearorder» G H S h76).2.2.2.1
  have h78 : SS A M G H := «lemma:sameside2» A T G H S M h71 h77 h75
  have h79 : SS M A G H := («lemma:samesidesymmetric» A M G H h78).1
  have h80 : RA G A N := h38.1
  have h81 : SS M N G H := «lemma:sameside2» M A G H G N h79 h70 h80
  have h82 : EE N H M H := («lemma:congruenceflip» H N H M h66).1
  have h83 : EE M H N H := «lemma:congruencesymmetric» N H M H h82
  have h84 : EE N G M G := («lemma:congruenceflip» G N G M h64).1
  have h85 : EE M G N G := «lemma:congruencesymmetric» N G M G h84
  have h86 : NE G H := h43
  have h87 : M = N := «proposition:07» G H M N h86 h85 h83 h81
  have h88 : N = M := «lemma:equalitysymmetric» M N h87
  have h89 : RA G A M := by subst h87; exact h39
  have h90 : (BE T M S) ∧ (RA G A M) := ⟨h34, h89⟩
  exact ⟨M, h90⟩

end Euclid
