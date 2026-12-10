import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_collinear4
import EuclidAuto.L_crossimpliesopposite
import EuclidAuto.L_diagonalsmeet
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_parallelNC
import EuclidAuto.L_ray4
import EuclidAuto.Prop26A
import EuclidAuto.Prop29B
import EuclidAuto.Prop34
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:diagonalsbisect» (A B C D : 𝕄) (h1 : PG A B C D) :
    ∃ X, (MI A X C) ∧ (MI B X D) := by
  obtain ⟨M, h2⟩ := «lemma:diagonalsmeet» A B C D h1
  have h5 : (PR A B C D) ∧ (PR A D B C) := h1
  have h8 : CR A C B D := ⟨M, (show BE A M C by bk), (show BE B M D by bk)⟩
  have h9 : PR A B C D := h1.1
  have h11 : NC A B D := («lemma:parallelNC» A B D C (by bk)).1
  have h12 : OS A B D C := («lemma:crossimpliesopposite» A C B D h8 h11).1
  have h16 : CR B D A C := ⟨M, (show BE B M D by bk), (show BE A M C by bk)⟩
  have h17 : NC A B C := («lemma:parallelNC» A B C D h9).1
  have h19 : OS B A C D := («lemma:crossimpliesopposite» B D A C h16 (by bk)).1
  have h20 : EE A B D C := («proposition:34» A B C D h1).2.1
  have h29 : NC M A B := by
    have hf : (CO M A B) → False := by
      intro h22
      have h23 : CO A M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A M C by bk)))))
      have h27 : CO A B C := «lemma:collinear4» M A B C h22 (by bk) (by bk)
      have h28 : NC A B C := («lemma:parallelNC» A B C D h9).1
      exact nc_co_false h28 h27
    exact nc_of_not_co hf
  have h30 : TR M A B := h29
  have h38 : NC M C D := by
    have hf : (CO M C D) → False := by
      intro h31
      have h32 : CO A M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A M C by bk)))))
      have h35 : CO C D A := «lemma:collinear4» M C D A h31 (by bk) (by bk)
      have h37 : NC A C D := («lemma:parallelNC» A B C D h9).2.1
      exact nc_co_false h37 (show CO A C D by bk)
    exact nc_of_not_co hf
  have h39 : TR M C D := h38
  have h44 : EA B A C A C D := «proposition:29B» B A C D (by bk) (by bk)
  have h46 : RA A C M := «lemma:ray4» A M C (Or.inl (show BE A M C by bk)) (by bk)
  have h48 : NC A B C := («lemma:parallelNC» A B C D (by bk)).1
  have h50 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h51 : EA B A C B A M := «lemma:equalangleshelper» B A C B A C B M (by bk) h50 h46
  have h53 : EA B A M A C D := «lemma:equalanglestransitive» B A M B A C A C D (by bk) h44
  have h55 : NC A C D := («lemma:parallelNC» A B C D (by bk)).2.1
  have h58 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h59 : RA C A M := «lemma:ray4» C M A (Or.inl (show BE C M A by bk)) (by bk)
  have h61 : EA A C D M C D := «lemma:equalangleshelper» A C D A C D M D (by bk) h59 h58
  have h62 : EA B A M M C D := «lemma:equalanglestransitive» B A M A C D M C D h53 h61
  have h63 : NC A C D := («lemma:parallelNC» A B C D (by bk)).2.1
  have h64 : CO A M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A M C by bk)))))
  have h67 : CO A C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h69 : NC M C D := «lemma:NChelper» A C D M C h63 (by bk) h67 (by bk)
  have h71 : EA B A M D C M := «lemma:equalanglestransitive» B A M M C D D C M h62 (by bk)
  have h74 : EA A B D B D C := «proposition:29B» A B D C (by bk) (by bk)
  have h76 : RA B D M := «lemma:ray4» B M D (Or.inl (show BE B M D by bk)) (by bk)
  have h78 : NC B A D := («lemma:parallelNC» B A D C (by bk)).1
  have h80 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h81 : EA A B D A B M := «lemma:equalangleshelper» A B D A B D A M (by bk) h80 h76
  have h83 : EA A B M B D C := «lemma:equalanglestransitive» A B M A B D B D C (by bk) h74
  have h85 : NC B D C := («lemma:parallelNC» B A D C (by bk)).2.1
  have h88 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h89 : RA D B M := «lemma:ray4» D M B (Or.inl (show BE D M B by bk)) (by bk)
  have h91 : EA B D C M D C := «lemma:equalangleshelper» B D C B D C M C (by bk) h89 h88
  have h92 : EA A B M M D C := «lemma:equalanglestransitive» A B M B D C M D C h83 h91
  have h93 : NC B D C := («lemma:parallelNC» B A D C (by bk)).2.1
  have h94 : CO B M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B M D by bk)))))
  have h97 : CO B D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h99 : NC M D C := «lemma:NChelper» B D C M D h93 (by bk) h97 (by bk)
  have h101 : EA A B M C D M := «lemma:equalanglestransitive» A B M M D C C D M h92 (by bk)
  have h102 : EA M A B M C D := «lemma:equalanglesflip» B A M D C M h71
  have h103 : (EE M A M C) ∧ (EE M B M D) ∧ (EA A M B C M D) := «proposition:26A» M A B M C D h30 h39 h102 h101 (by bk)
  have h108 : MI A M C := ⟨(show BE A M C by bk), (show EE A M M C by bk)⟩
  have h109 : MI B M D := ⟨(show BE B M D by bk), (show EE B M M D by bk)⟩
  exact ⟨M, (show (MI A M C) ∧ (MI B M D) by bk)⟩

end Euclid
