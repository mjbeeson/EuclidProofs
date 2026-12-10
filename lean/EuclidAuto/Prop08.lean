import EuclidAuto.Basic
import EuclidAuto.L_ray4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:08» (A B C D E F : 𝕄) (h1 : TR A B C) (h2 : TR D E F) (h3 : EE A B D E) (h4 : EE A C D F) (h5 : EE B C E F) :
    (EA B A C E D F) ∧ (EA C B A F E D) ∧ (EA A C B D F E) := by
  have h12 : NC A B C := h1
  have h13 : NC D E F := h2
  have h16 : NE A B := by
    intro h14
    have h15 : CO A B C := Or.inl h14
    exact nc_co_false h12 h15
  have h20 : NE B C := by
    intro h18
    have h19 : CO A B C := Or.inr (Or.inr (Or.inl h18))
    exact nc_co_false h12 h19
  have h24 : NE D E := by
    intro h22
    have h23 : CO D E F := Or.inl h22
    exact nc_co_false h13 h23
  have h28 : NE A C := by
    intro h26
    have h27 : CO A B C := Or.inr (Or.inl h26)
    exact nc_co_false h12 h27
  have h32 : NE D F := by
    intro h30
    have h31 : CO D E F := Or.inr (Or.inl h30)
    exact nc_co_false h13 h31
  have h36 : NE E F := by
    intro h34
    have h35 : CO D E F := Or.inr (Or.inr (Or.inl h34))
    exact nc_co_false h13 h35
  have h38 : RA D E E := «lemma:ray4» D E E (Or.inr (Or.inl (show E = E by bk))) h24
  have h39 : RA D F F := «lemma:ray4» D F F (Or.inr (Or.inl (show F = F by bk))) h32
  have h40 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) h16
  have h41 : RA A C C := «lemma:ray4» A C C (Or.inr (Or.inl (show C = C by bk))) h28
  have h44 : NC B A C := by
    have hf : (CO B A C) → False := by
      intro h42
      exact nc_co_false h12 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h45 : EA B A C E D F := ⟨B, C, E, F, h40, h41, h38, h39, h3, h4, h5, h44⟩
  have h49 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl (show F = F by bk))) h36
  have h50 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h51 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) h20
  have h52 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h55 : NC C B A := by
    have hf : (CO C B A) → False := by
      intro h53
      exact nc_co_false h12 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h56 : EA C B A F E D := ⟨C, A, F, D, h51, h52, h49, h50, (show EE B C E F by bk), (show EE B A E D by bk), (show EE C A F D by bk), h55⟩
  have h60 : RA F D D := «lemma:ray4» F D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h61 : RA F E E := «lemma:ray4» F E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
  have h62 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h63 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h66 : NC A C B := by
    have hf : (CO A C B) → False := by
      intro h64
      exact nc_co_false h12 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h67 : EA A C B D F E := ⟨A, B, D, E, h62, h63, h60, h61, (show EE C A F D by bk), (show EE C B F E by bk), (show EE A B D E by bk), h66⟩
  exact (show (EA B A C E D F) ∧ (EA C B A F E D) ∧ (EA A C B D F E) by bk)

end Euclid
