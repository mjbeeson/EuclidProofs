import EuclidLean.Basic
import EuclidLean.L_collinear4
import EuclidLean.L_collinearitypreserved
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray2
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:equalanglessymmetric» (A B C a b c : 𝕄) (h1 : EA A B C a b c) :
    EA a b c A B C := by
  obtain ⟨U, V, u, v, h2⟩ := id h1
  have h3 : RA B A U := h2.1
  have h4 : RA B C V := h2.2.1
  have h5 : RA b a u := h2.2.2.1
  have h6 : RA b c v := h2.2.2.2.1
  have h7 : EE B U b u := h2.2.2.2.2.1
  have h8 : EE B V b v := h2.2.2.2.2.2.1
  have h9 : EE U V u v := h2.2.2.2.2.2.2.1
  have h10 : EE b u B U := «lemma:congruencesymmetric» B U b u h7
  have h11 : EE b v B V := «lemma:congruencesymmetric» B V b v h8
  have h43 : NC a b c := by
    have hf : (CO a b c) → False := by
      intro h12
      have h13 : CO b a u := «lemma:rayimpliescollinear» b a u h5
      have h14 : CO b c v := «lemma:rayimpliescollinear» b c v h6
      have h15 : CO B A U := «lemma:rayimpliescollinear» B A U h3
      have h16 : CO B C V := «lemma:rayimpliescollinear» B C V h4
      have h17 : CO a b u := («lemma:collinearorder» b a u h13).1
      have h18 : CO a b c := h12
      have h19 : NE b a := «lemma:ray2» b a u h5
      have h20 : NE a b := «lemma:inequalitysymmetric» b a h19
      have h21 : CO b u c := «lemma:collinear4» a b u c h17 h18 h20
      have h22 : CO c b u := («lemma:collinearorder» b u c h21).2.2.1
      have h23 : CO c b v := («lemma:collinearorder» b c v h14).1
      have h24 : NE b c := «lemma:ray2» b c v h6
      have h25 : NE c b := «lemma:inequalitysymmetric» b c h24
      have h26 : CO b u v := «lemma:collinear4» c b u v h22 h23 h25
      have h27 : EE b u B U := h10
      have h28 : EE b v B V := h11
      have h29 : EE u v U V := «lemma:congruencesymmetric» U V u v h9
      have h30 : CO B U V := «lemma:collinearitypreserved» b u v B U V h26 h27 h28 h29
      have h31 : CO U B V := («lemma:collinearorder» B U V h30).1
      have h32 : CO U B A := («lemma:collinearorder» B A U h15).2.2.1
      have h33 : NE B U := «lemma:raystrict» B A U h3
      have h34 : NE U B := «lemma:inequalitysymmetric» B U h33
      have h35 : CO B V A := «lemma:collinear4» U B V A h31 h32 h34
      have h36 : CO V B A := («lemma:collinearorder» B V A h35).1
      have h37 : CO V B C := («lemma:collinearorder» B C V h16).2.2.1
      have h38 : NE B V := «lemma:raystrict» B C V h4
      have h39 : NE V B := «lemma:inequalitysymmetric» B V h38
      have h40 : CO B A C := «lemma:collinear4» V B A C h36 h37 h39
      have h41 : CO A B C := («lemma:collinearorder» B A C h40).1
      have h42 : NC A B C := h2.2.2.2.2.2.2.2
      exact nc_co_false h42 h41
    exact nc_of_not_co hf
  have h44 : RA b a u := h2.2.2.1
  have h45 : RA b c v := h2.2.2.2.1
  have h46 : RA B A U := h2.1
  have h47 : RA B C V := h2.2.1
  have h48 : EE b v B V := h11
  have h49 : EE u v U V := «lemma:congruencesymmetric» U V u v h9
  have h50 : EA a b c A B C := ⟨u, v, U, V, h44, h45, h46, h47, h10, h48, h49, h43⟩
  exact h50

end Euclid
