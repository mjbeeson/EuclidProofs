import EuclidAuto.Basic
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_collinear4
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_ray4
import EuclidAuto.Prop05
import EuclidAuto.Prop19
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:20» (A B C : 𝕄) (h1 : TR A B C) :
    TG B A A C B C := by
  have h2 : NC A B C := h1
  have h6 : NE B A := by
    intro h3
    have h4 : CO B A C := Or.inl h3
    exact nc_co_false h2 (show CO A B C by bk)
  have h9 : NE B C := by
    intro h7
    have h8 : CO A B C := Or.inr (Or.inr (Or.inl h7))
    exact nc_co_false h2 h8
  have h15 : NE C A := by
    intro h11
    have h12 : CO B C A := Or.inr (Or.inr (Or.inl h11))
    exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
  obtain ⟨D, h16⟩ := «lemma:extension» B A C A h6 h15
  have h31 : NC A D C := by
    have hf : (CO A D C) → False := by
      intro h24
      have h25 : CO B A D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B A D by bk)))))
      have h30 : CO A B C := «lemma:collinear4» D A B C (by bk) (by bk) (by bk)
      exact nc_co_false h2 h30
    exact nc_of_not_co hf
  have h34 : NE D C := by
    intro h32
    have h33 : CO A D C := Or.inr (Or.inr (Or.inl h32))
    exact nc_co_false h31 h33
  have h35 : TR A D C := h31
  have h36 : IS A D C := ⟨h35, (show EE A D A C by bk)⟩
  have h37 : EA A D C A C D := «proposition:05» A D C h36
  have h40 : NC A C D := by
    have hf : (CO A C D) → False := by
      intro h38
      exact nc_co_false h31 (show CO A D C by bk)
    exact nc_of_not_co hf
  have h42 : EA A D C D C A := «lemma:equalanglestransitive» A D C A C D D C A h37 (by bk)
  have h48 : NE C D := by
    intro h46
    have h47 : CO A C D := Or.inr (Or.inr (Or.inl h46))
    exact nc_co_false h40 h47
  have h49 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl (show D = D by bk))) h48
  have h50 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h52 : AO A D C D C B := ⟨D, A, B, (show BE D A B by bk), h49, h50, h42⟩
  have h53 : RA D A B := «lemma:ray4» D B A (Or.inr (Or.inr ((show BE D A B by bk)))) (by bk)
  have h54 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl (show C = C by bk))) h34
  have h55 : RA D B B := «lemma:ray4» D B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h60 : EA A D C B D C := ⟨B, C, B, C, h53, h54, h55, h54, (show EE D B D B by bk), (show EE D C D C by bk), (show EE B C B C by bk), (show NC A D C by bk)⟩
  have h62 : AO B D C D C B := «lemma:angleorderrespectscongruence2» A D C D C B B D C h52 (by bk)
  have h71 : NC B C D := by
    have hf : (CO B C D) → False := by
      intro h63
      have h64 : CO B A D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B A D by bk)))))
      have h69 : CO B A C := «lemma:collinear4» D B A C (by bk) (by bk) (by bk)
      exact nc_co_false h2 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h74 : NC C D B := by
    have hf : (CO C D B) → False := by
      intro h72
      exact nc_co_false h71 (show CO B C D by bk)
    exact nc_of_not_co hf
  have h77 : AO C D B D C B := «lemma:angleorderrespectscongruence2» B D C D C B C D B h62 (by bk)
  have h78 : AO C D B B C D := «lemma:angleorderrespectscongruence» C D B D C B B C D h77 (by bk)
  have h79 : TR B C D := h71
  have h81 : LT B C B D := «proposition:19» B C D h79 (by bk)
  have h85 : TG B A A C B C := ⟨D, (show BE B A D by bk), (show EE A D A C by bk), (show LT B C B D by bk)⟩
  exact h85

end Euclid
