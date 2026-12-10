import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_7
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearright
import EuclidAuto.L_erectedperpendicularunique3
import EuclidAuto.L_extensionunique
import EuclidAuto.Prop10
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.09» (J M A B C D : 𝕄) (h1 : CI J M M A) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : NE A B) (h6 : NE A C) (h7 : NE B C) (h8 : EE D A D B) (h9 : EE D A D C) :
    D = M := by
  have h10 : EE M A M A := «axiom:circle-center-radius» J M M A A h1 h2
  have h11 : EE M B M A := «axiom:circle-center-radius» J M M A B h1 h3
  have h12 : EE M C M A := «axiom:circle-center-radius» J M M A C h1 h4
  have h15 : EE M B M C := «cn:congruencetransitive» M A M B M C (by bk) (by bk)
  have h16 : EE D B D C := «cn:congruencetransitive» D A D B D C h8 h9
  obtain ⟨E, h17⟩ := «proposition:10» A B h5
  obtain ⟨F, h20⟩ := «proposition:10» B C h7
  have h28 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E B by bk)))))
  have h29 : CO B F C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B F C by bk)))))
  have h105 : D = M := by
    have hf : (NE D M) → False := by
      intro h36
      have h43 : CO E D M := by
        have hf : (NC E D M) → False := by
          intro h37
          have h40 : RR A E D := ⟨B, (show BE A E B by bk), (show EE A E B E by bk), (show EE A D B D by bk), (show NE E D by bk)⟩
          have h41 : RR A E M := ⟨B, (show BE A E B by bk), (show EE A E B E by bk), (show EE A M B M by bk), (show NE E M by bk)⟩
          have h42 : CO E D M := «lemma:erectedperpendicularunique3» A E D M h40 h41
          exact nc_co_false h37 h42
        exact co_of_not_nc hf
      have h50 : CO F D M := by
        have hf : (NC F D M) → False := by
          intro h44
          have h47 : RR B F D := ⟨C, (show BE B F C by bk), (show EE B F C F by bk), (show EE B D C D by bk), (show NE F D by bk)⟩
          have h48 : RR B F M := ⟨C, (show BE B F C by bk), (show EE B F C F by bk), (show EE B M C M by bk), (show NE F M by bk)⟩
          have h49 : CO F D M := «lemma:erectedperpendicularunique3» B F D M h47 h48
          exact nc_co_false h44 h49
        exact co_of_not_nc hf
      have h59 : NE E F := by
        intro h51
        have h52 : BE B E C := by have hr := (show BE B F C by bk); subst h51; exact hr
        have h53 : EE E B E C := by have hr := (show EE F B F C by bk); subst h51; exact hr
        have h56 : EE E A E C := «cn:congruencetransitive» E B E A E C (by bk) h53
        have h57 : A = C := «lemma:extensionunique» B E A C (by bk) h52 h56
        exact (show NE A C by bk) h57
      have h64 : CO D E F := «lemma:collinear4» M D E F (by bk) (by bk) (by bk)
      have h65 : CO D F E := «lemma:collinear4» M D F E (by bk) (by bk) (by bk)
      have h84 : RR F E B := by
        have hor : (D = E) ∨ (NE D E) := Classical.byCases (fun h : D = E => Or.inl h) (fun h => Or.inr h)
        rcases hor with h67 | h77
        · have h69 : NE E M := by subst h67; exact h36
          have h70 : RR A E M := ⟨B, (show BE A E B by bk), (show EE A E B E by bk), (show EE A M B M by bk), h69⟩
          have h71 : RR B E M := «lemma:collinearright» A E M B h70 h28 (by bk)
          have h72 : RR M E B := «lemma:8.2» B E M h71
          have h73 : CO F E M := by subst h67; exact h50
          have h75 : RR F E B := «lemma:collinearright» M E B F h72 (by bk) (by bk)
          exact h75
        · have h79 : RR A E D := ⟨B, (show BE A E B by bk), (show EE A E B E by bk), (show EE A D B D by bk), (show NE E D by bk)⟩
          have h80 : RR B E D := «lemma:collinearright» A E D B h79 h28 (by bk)
          have h81 : RR D E B := «lemma:8.2» B E D h80
          have h82 : RR F E B := «lemma:collinearright» D E B F h81 h64 (by bk)
          exact h82
      have h103 : RR B F E := by
        have hor : (D = F) ∨ (NE D F) := Classical.byCases (fun h : D = F => Or.inl h) (fun h => Or.inr h)
        rcases hor with h86 | h96
        · have h88 : NE F M := by subst h86; exact h36
          have h89 : RR B F M := ⟨C, (show BE B F C by bk), (show EE B F C F by bk), (show EE B M C M by bk), h88⟩
          have h90 : RR M F B := «lemma:8.2» B F M h89
          have h91 : CO E F M := by subst h86; exact h43
          have h93 : RR E F B := «lemma:collinearright» M F B E h90 (by bk) h59
          have h94 : RR B F E := «lemma:8.2» E F B h93
          exact h94
        · have h98 : RR B F D := ⟨C, (show BE B F C by bk), (show EE B F C F by bk), (show EE B D C D by bk), (show NE F D by bk)⟩
          have h99 : RR D F B := «lemma:8.2» B F D h98
          have h100 : RR E F B := «lemma:collinearright» D F B E h99 h65 h59
          have h101 : RR B F E := «lemma:8.2» E F B h100
          exact h101
      have h104 : ¬(RR B F E) := «lemma:8.7» F E B h84
      exact h104 h103
    exact Classical.byContradiction hf
  exact h105

end Euclid
