import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearitypreserved
import EuclidAuto.L_collinearorder
import EuclidAuto.L_congruencesymmetric
import EuclidAuto.L_inequalitysymmetric
import EuclidAuto.L_ray2
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:equalanglesNC» (A B C a b c : 𝕄) (h1 : EA A B C a b c) :
    NC a b c := by
  obtain ⟨U, V, u, v, h2⟩ := id h1
  have h3 : RA B A U := h2.1
  have h4 : RA B C V := h2.2.1
  have h5 : RA b a u := h2.2.2.1
  have h6 : RA b c v := h2.2.2.2.1
  have h7 : EE B U b u := h2.2.2.2.2.1
  have h8 : EE B V b v := h2.2.2.2.2.2.1
  have h9 : EE U V u v := h2.2.2.2.2.2.2.1
  have h10 : NC A B C := h2.2.2.2.2.2.2.2
  have h11 : NE b a := «lemma:ray2» b a u h5
  have h12 : NE a b := «lemma:inequalitysymmetric» b a h11
  have h13 : EE b u B U := «lemma:congruencesymmetric» B U b u h7
  have h14 : EE b v B V := «lemma:congruencesymmetric» B V b v h8
  have h15 : CO B A U := «lemma:rayimpliescollinear» B A U h3
  have h16 : CO B C V := «lemma:rayimpliescollinear» B C V h4
  have h17 : CO b a u := «lemma:rayimpliescollinear» b a u h5
  have h18 : CO b c v := «lemma:rayimpliescollinear» b c v h6
  have h19 : CO a b u := («lemma:collinearorder» b a u h17).1
  have h52 : NC a b c := by
    have hf : (CO a b c) → False := by
      intro h20
      have h21 : CO b u c := «lemma:collinear4» a b u c h19 h20 h12
      have h22 : CO c b u := («lemma:collinearorder» b u c h21).2.2.1
      have h23 : CO c b v := («lemma:collinearorder» b c v h18).1
      have h24 : NE b c := «lemma:ray2» b c v h6
      have h25 : NE c b := «lemma:inequalitysymmetric» b c h24
      have h26 : CO b u v := «lemma:collinear4» c b u v h22 h23 h25
      have h27 : EE b u B U := h13
      have h28 : EE b v B V := h14
      have h29 : EE u v U V := «lemma:congruencesymmetric» U V u v h9
      have h30 : CO B U V := «lemma:collinearitypreserved» b u v B U V h26 h27 h28 h29
      have h31 : CO B A U := h15
      have h32 : CO B U A := («lemma:collinearorder» B A U h31).2.2.2.1
      have h33 : NE B U := «lemma:raystrict» B A U h3
      have h34 : CO U V A := «lemma:collinear4» B U V A h30 h32 h33
      have h35 : CO U V B := («lemma:collinearorder» B U V h30).2.1
      have h45 : CO V A B := by
        have hor : (U = V) ∨ (NE U V) := Classical.byCases (fun h : U = V => Or.inl h) (fun h => Or.inr h)
        rcases hor with h37 | h42
        · have h38 : CO B A U := h15
          have h39 : CO B A V := by subst h37; exact h15
          have h40 : CO V A B := («lemma:collinearorder» B A V h39).2.2.2.2
          exact h40
        · have h43 : CO V A B := «lemma:collinear4» U V A B h34 h35 h42
          exact h43
      have h46 : CO V B A := («lemma:collinearorder» V A B h45).2.2.2.1
      have h47 : CO V B C := («lemma:collinearorder» B C V h16).2.2.1
      have h48 : NE B V := «lemma:raystrict» B C V h4
      have h49 : NE V B := «lemma:inequalitysymmetric» B V h48
      have h50 : CO B A C := «lemma:collinear4» V B A C h46 h47 h49
      have h51 : CO A B C := («lemma:collinearorder» B A C h50).1
      exact nc_co_false h10 h51
    exact nc_of_not_co hf
  exact h52

end Euclid
