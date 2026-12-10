import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_7
import EuclidLean.L_NCdistinct
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_erectedperpendicularunique3
import EuclidLean.L_extensionunique
import EuclidLean.L_inequalitysymmetric
import EuclidLean.Prop10

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.09» (J M A B C D : 𝕄) (h1 : CI J M M A) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : NE A B) (h6 : NE A C) (h7 : NE B C) (h8 : EE D A D B) (h9 : EE D A D C) :
    D = M := by
  have h10 : EE M A M A := «axiom:circle-center-radius» J M M A A h1 h2
  have h11 : EE M B M A := «axiom:circle-center-radius» J M M A B h1 h3
  have h12 : EE M C M A := «axiom:circle-center-radius» J M M A C h1 h4
  have h13 : EE M A M B := «lemma:congruencesymmetric» M B M A h11
  have h14 : EE M A M C := «lemma:congruencesymmetric» M C M A h12
  have h15 : EE M B M C := «cn:congruencetransitive» M A M B M C h13 h14
  have h16 : EE D B D C := «cn:congruencetransitive» D A D B D C h8 h9
  obtain ⟨E, h17⟩ := «proposition:10» A B h5
  have h18 : BE A E B := h17.1
  have h19 : EE E A E B := h17.2
  obtain ⟨F, h20⟩ := «proposition:10» B C h7
  have h21 : BE B F C := h20.1
  have h22 : EE F B F C := h20.2
  have h23 : NE E B := («lemma:betweennotequal» A E B h18).1
  have h24 : NE B E := «lemma:inequalitysymmetric» E B h23
  have h25 : NE F C := («lemma:betweennotequal» B F C h21).1
  have h26 : NE B F := («lemma:betweennotequal» B F C h21).2.1
  have h27 : NE F B := «lemma:inequalitysymmetric» B F h26
  have h28 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h18))))
  have h29 : CO B F C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21))))
  have h30 : EE A E B E := («lemma:congruenceflip» E A E B h19).1
  have h31 : EE A D B D := («lemma:congruenceflip» D A D B h8).1
  have h32 : EE A M B M := («lemma:congruenceflip» M A M B h13).1
  have h33 : EE B F C F := («lemma:congruenceflip» F B F C h22).1
  have h34 : EE B D C D := («lemma:congruenceflip» D B D C h16).1
  have h35 : EE B M C M := («lemma:congruenceflip» M B M C h15).1
  have h105 : D = M := by
    have hf : (NE D M) → False := by
      intro h36
      have h43 : CO E D M := by
        have hf : (NC E D M) → False := by
          intro h37
          have h38 : NE E D := («lemma:NCdistinct» E D M h37).1
          have h39 : NE E M := («lemma:NCdistinct» E D M h37).2.2.1
          have h40 : RR A E D := ⟨B, h18, h30, h31, h38⟩
          have h41 : RR A E M := ⟨B, h18, h30, h32, h39⟩
          have h42 : CO E D M := «lemma:erectedperpendicularunique3» A E D M h40 h41
          exact nc_co_false h37 h42
        exact co_of_not_nc hf
      have h50 : CO F D M := by
        have hf : (NC F D M) → False := by
          intro h44
          have h45 : NE F D := («lemma:NCdistinct» F D M h44).1
          have h46 : NE F M := («lemma:NCdistinct» F D M h44).2.2.1
          have h47 : RR B F D := ⟨C, h21, h33, h34, h45⟩
          have h48 : RR B F M := ⟨C, h21, h33, h35, h46⟩
          have h49 : CO F D M := «lemma:erectedperpendicularunique3» B F D M h47 h48
          exact nc_co_false h44 h49
        exact co_of_not_nc hf
      have h59 : NE E F := by
        intro h51
        have h52 : BE B E C := by subst h51; exact h21
        have h53 : EE E B E C := by subst h51; exact h22
        have h54 : BE B E A := «axiom:betweennesssymmetry» A E B h18
        have h55 : EE E B E A := «lemma:congruencesymmetric» E A E B h19
        have h56 : EE E A E C := «cn:congruencetransitive» E B E A E C h55 h53
        have h57 : A = C := «lemma:extensionunique» B E A C h54 h52 h56
        have h58 : NE A C := h6
        exact h58 h57
      have h60 : NE F E := «lemma:inequalitysymmetric» E F h59
      have h61 : CO M D E := («lemma:collinearorder» E D M h43).2.2.2.2
      have h62 : CO M D F := («lemma:collinearorder» F D M h50).2.2.2.2
      have h63 : NE M D := «lemma:inequalitysymmetric» D M h36
      have h64 : CO D E F := «lemma:collinear4» M D E F h61 h62 h63
      have h65 : CO D F E := «lemma:collinear4» M D F E h62 h61 h63
      have h84 : RR F E B := by
        have hor : (D = E) ∨ (NE D E) := Classical.byCases (fun h : D = E => Or.inl h) (fun h => Or.inr h)
        rcases hor with h67 | h77
        · have h68 : E = D := «lemma:equalitysymmetric» D E h67
          have h69 : NE E M := by subst h67; exact h36
          have h70 : RR A E M := ⟨B, h18, h30, h32, h69⟩
          have h71 : RR B E M := «lemma:collinearright» A E M B h70 h28 h24
          have h72 : RR M E B := «lemma:8.2» B E M h71
          have h73 : CO F E M := by subst h67; exact h50
          have h74 : CO M E F := («lemma:collinearorder» F E M h73).2.2.2.2
          have h75 : RR F E B := «lemma:collinearright» M E B F h72 h74 h60
          exact h75
        · have h78 : NE E D := «lemma:inequalitysymmetric» D E h77
          have h79 : RR A E D := ⟨B, h18, h30, h31, h78⟩
          have h80 : RR B E D := «lemma:collinearright» A E D B h79 h28 h24
          have h81 : RR D E B := «lemma:8.2» B E D h80
          have h82 : RR F E B := «lemma:collinearright» D E B F h81 h64 h60
          exact h82
      have h103 : RR B F E := by
        have hor : (D = F) ∨ (NE D F) := Classical.byCases (fun h : D = F => Or.inl h) (fun h => Or.inr h)
        rcases hor with h86 | h96
        · have h87 : F = D := «lemma:equalitysymmetric» D F h86
          have h88 : NE F M := by subst h86; exact h36
          have h89 : RR B F M := ⟨C, h21, h33, h35, h88⟩
          have h90 : RR M F B := «lemma:8.2» B F M h89
          have h91 : CO E F M := by subst h86; exact h43
          have h92 : CO M F E := («lemma:collinearorder» E F M h91).2.2.2.2
          have h93 : RR E F B := «lemma:collinearright» M F B E h90 h92 h59
          have h94 : RR B F E := «lemma:8.2» E F B h93
          exact h94
        · have h97 : NE F D := «lemma:inequalitysymmetric» D F h96
          have h98 : RR B F D := ⟨C, h21, h33, h34, h97⟩
          have h99 : RR D F B := «lemma:8.2» B F D h98
          have h100 : RR E F B := «lemma:collinearright» D F B E h99 h65 h59
          have h101 : RR B F E := «lemma:8.2» E F B h100
          exact h101
      have h104 : ¬(RR B F E) := «lemma:8.7» F E B h84
      exact h104 h103
    exact Classical.byContradiction hf
  exact h105

end Euclid
