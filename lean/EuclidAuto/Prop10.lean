import EuclidAuto.Basic
import EuclidAuto.L_betweennesspreserved
import EuclidAuto.L_collinear4
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_differenceofparts
import EuclidAuto.L_doublereverse
import EuclidAuto.L_extension
import EuclidAuto.L_interior5
import EuclidAuto.L_twolines
import EuclidAuto.Prop01
import EuclidAuto.Prop03
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:10» (A B : 𝕄) (h1 : NE A B) :
    ∃ X, (BE A X B) ∧ (EE X A X B) := by
  obtain ⟨C, h2⟩ := «proposition:01» A B h1
  have h5 : NC A B C := (show TR A B C by bk)
  have h6 : (EE A B B C) ∧ (EE B C C A) := (show EL A B C by bk)
  have h8 : EE A C C B := («lemma:doublereverse» B C C A (by bk)).1
  have h13 : NE C B := by
    intro h10
    have h11 : CO A C B := Or.inr (Or.inr (Or.inl h10))
    exact nc_co_false h5 (show CO A B C by bk)
  obtain ⟨D, h14⟩ := «lemma:extension» C B A B h13 h1
  have h19 : NE C A := by
    intro h16
    have h17 : CO B C A := Or.inr (Or.inr (Or.inl h16))
    exact nc_co_false h5 (show CO A B C by bk)
  obtain ⟨E, h20⟩ := «lemma:extension» C A A B h19 h1
  have h41 : NC D C E := by
    have hf : (CO D C E) → False := by
      intro h26
      have h27 : CO C A E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C A E by bk)))))
      have h28 : CO C B D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C B D by bk)))))
      have h33 : CO C D A := «lemma:collinear4» E C D A (by bk) (by bk) (by bk)
      have h38 : CO C B A := «lemma:collinear4» D C B A (by bk) (by bk) (by bk)
      exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
    exact nc_of_not_co hf
  obtain ⟨F, h42⟩ := «postulate:Pasch-inner» D B C E A (by bk) (by bk) h41
  have h57 : NC A D C := by
    have hf : (CO A D C) → False := by
      intro h50
      have h51 : CO C B D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C B D by bk)))))
      have h54 : CO C A B := «lemma:collinear4» D C A B (by bk) (by bk) (by bk)
      exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
    exact nc_of_not_co hf
  obtain ⟨M, h58⟩ := «postulate:Pasch-inner» A F D C B (by bk) (by bk) h57
  have h63 : EE B D A E := «lemma:congruencetransitive» B D A B A E (by bk) (by bk)
  have h65 : EE A B B A := «cn:equalityreverse» A B
  have h69 : EE B E A D := «axiom:5-line» A E B D C B C A (by bk) (by bk) h65 (by bk) (by bk) (by bk)
  have h72 : LT B F B E := ⟨F, (show BE B F E by bk), (show EE B F B F by bk)⟩
  obtain ⟨G, h74⟩ := «proposition:03» B F B E A D h72 (by bk)
  have h77 : EE G D F E := «lemma:differenceofparts» A G B F D E (by bk) (by bk) (by bk) (by bk)
  have h78 : EE E F D G := («lemma:doublereverse» G D F E h77).1
  have h79 : EE F B G A := («lemma:doublereverse» A G B F (by bk)).1
  have h82 : EE B A A B := «cn:equalityreverse» B A
  have h85 : EE F A G B := «lemma:interior5» E F B D G A A B (by bk) (by bk) h78 h79 (by bk) h82
  have h88 : EE E D D E := «cn:equalityreverse» E D
  have h89 : EE F D G E := «lemma:interior5» E F B D G A D E (by bk) (by bk) h78 h79 h88 (by bk)
  have h94 : BE B G E := «lemma:betweennesspreserved» A F B G D E (by bk) (by bk) (by bk) (by bk)
  have h114 : NC A D E := by
    have hf : (CO A D E) → False := by
      intro h96
      have h97 : CO C A E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C A E by bk)))))
      have h101 : CO E D C := «lemma:collinear4» A E D C (by bk) (by bk) (by bk)
      have h106 : CO C D A := «lemma:collinear4» E C D A (by bk) (by bk) (by bk)
      have h107 : CO C B D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C B D by bk)))))
      have h112 : CO C A B := «lemma:collinear4» D C A B (by bk) (by bk) (by bk)
      exact nc_co_false h5 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h123 : NC A D B := by
    have hf : (CO A D B) → False := by
      intro h115
      have h117 : CO C B D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C B D by bk)))))
      have h121 : CO B A C := «lemma:collinear4» D B A C (by bk) (by bk) (by bk)
      exact nc_co_false h5 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h124 : CU A D E B G := ⟨(show BE A G D by bk), (show BE E G B by bk), h114, h123⟩
  have h127 : CU A D E B F := ⟨(show BE A F D by bk), (show BE E F B by bk), h114, h123⟩
  have h142 : NC D E B := by
    have hf : (CO D E B) → False := by
      intro h128
      have h129 : CO C B D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C B D by bk)))))
      have h134 : CO B C E := «lemma:collinear4» D B C E (by bk) (by bk) (by bk)
      have h135 : CO C A E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C A E by bk)))))
      have h140 : CO C A B := «lemma:collinear4» E C A B (by bk) (by bk) (by bk)
      exact nc_co_false h5 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h143 : G = F := «lemma:twolines» A D E B G F h124 h127 h142
  have h145 : EE A F B F := by have hr := (show EE A G B F by bk); subst h143; exact hr
  have h150 : EE M A M B := «lemma:interior5» C M F C M F A B (by bk) (by bk) (by bk) (by bk) (by bk) (by bk)
  exact ⟨M, (show (BE A M B) ∧ (EE M A M B) by bk)⟩

end Euclid
