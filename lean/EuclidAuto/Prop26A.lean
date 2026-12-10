import EuclidAuto.Basic
import EuclidAuto.L_angledistinct
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_ray4
import EuclidAuto.L_raystrict
import EuclidAuto.L_trichotomy1
import EuclidAuto.Prop04
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:26A» (A B C D E F : 𝕄) (h1 : TR A B C) (h2 : TR D E F) (h3 : EA A B C D E F) (h4 : EA B C A E F D) (h5 : EE B C E F) :
    (EE A B D E) ∧ (EE A C D F) ∧ (EA B A C E D F) := by
  have h6 : NC A B C := h1
  have h9 : NE A B := by
    intro h7
    have h8 : CO A B C := Or.inl h7
    exact nc_co_false h6 h8
  have h13 : NE B C := by
    intro h11
    have h12 : CO A B C := Or.inr (Or.inr (Or.inl h11))
    exact nc_co_false h6 h12
  have h17 : NE A C := by
    intro h15
    have h16 : CO A B C := Or.inr (Or.inl h15)
    exact nc_co_false h6 h16
  have h49 : ¬(LT D E A B) := by
    intro h19
    have h20 : EE A B B A := «cn:equalityreverse» A B
    have h21 : LT D E B A := «lemma:lessthancongruence» D E A B B A h19 h20
    obtain ⟨G, h22⟩ := id h21
    have h27 : RA B A G := «lemma:ray4» B G A (Or.inl (show BE B G A by bk)) (by bk)
    have h29 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) h13
    have h33 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl (show G = G by bk))) (by bk)
    have h36 : EA A B C G B C := ⟨G, C, G, C, h27, h29, h33, h29, (show EE B G B G by bk), (show EE B C B C by bk), (show EE G C G C by bk), h6⟩
    have h38 : EA G B C D E F := «lemma:equalanglestransitive» G B C A B C D E F (by bk) h3
    have h39 : (EE G C D F) ∧ (EA B G C E D F) ∧ (EA B C G E F D) := «proposition:04» B G E D C F (by bk) h5 h38
    have h42 : EA B C G B C A := «lemma:equalanglestransitive» B C G E F D B C A (by bk) (by bk)
    have h44 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
    have h46 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
    have h47 : AO B C A B C A := ⟨B, G, A, (show BE B G A by bk), h44, h46, (show EA B C A B C G by bk)⟩
    have h48 : ¬(AO B C A B C A) := «lemma:angletrichotomy» B C A B C A h47
    exact h48 h47
  have h91 : ¬(LT A B D E) := by
    intro h50
    have h51 : EE D E E D := «cn:equalityreverse» D E
    have h52 : LT A B E D := «lemma:lessthancongruence» A B D E E D h50 h51
    obtain ⟨G, h53⟩ := id h52
    have h58 : RA E D G := «lemma:ray4» E G D (Or.inl (show BE E G D by bk)) (by bk)
    have h61 : NC D E F := h2
    have h64 : NE E F := by
      intro h62
      have h63 : CO D E F := Or.inr (Or.inr (Or.inl h62))
      exact nc_co_false h61 h63
    have h65 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl (show F = F by bk))) h64
    have h69 : NE E G := «lemma:raystrict» E D G h58
    have h70 : RA E G G := «lemma:ray4» E G G (Or.inr (Or.inl (show G = G by bk))) h69
    have h73 : EA D E F G E F := ⟨G, F, G, F, h58, h65, h70, h65, (show EE E G E G by bk), (show EE E F E F by bk), (show EE G F G F by bk), h61⟩
    have h76 : EA G E F A B C := «lemma:equalanglestransitive» G E F D E F A B C (by bk) (by bk)
    have h78 : (EE G F A C) ∧ (EA E G F B A C) ∧ (EA E F G B C A) := «proposition:04» E G B A F C (by bk) (by bk) h76
    have h80 : EA E F G E F D := «lemma:equalanglestransitive» E F G B C A E F D (by bk) h4
    have h82 : NC E F G := «lemma:equalanglesNC» E F D E F G (by bk)
    have h84 : NE E F := («lemma:angledistinct» E F G E F G (by bk)).1
    have h86 : RA F E E := «lemma:ray4» F E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
    have h87 : NE F D := («lemma:angledistinct» E F D E F G (by bk)).2.1
    have h88 : RA F D D := «lemma:ray4» F D D (Or.inr (Or.inl (show D = D by bk))) h87
    have h89 : AO E F D E F D := ⟨E, G, D, (show BE E G D by bk), h86, h88, (show EA E F D E F G by bk)⟩
    have h90 : ¬(AO E F D E F D) := «lemma:angletrichotomy» E F D E F D h89
    exact h90 h89
  have h95 : NE D E := by
    intro h92
    have h93 : CO D E F := Or.inl h92
    have h94 : NC D E F := h2
    exact nc_co_false h94 h93
  have h97 : EE A B D E := «lemma:trichotomy1» A B D E h91 h49 h9 (by bk)
  have h99 : (EE A C D F) ∧ (EA B A C E D F) ∧ (EA B C A E F D) := «proposition:04» B A E D C F (by bk) h5 h3
  exact (show (EE A B D E) ∧ (EE A C D F) ∧ (EA B A C E D F) by bk)

end Euclid
