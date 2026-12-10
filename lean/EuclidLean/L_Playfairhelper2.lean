import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_Playfairhelper
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearbetween
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_crisscross
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:Playfairhelper2» (A B C D E : 𝕄) (h1 : PR A B C D) (h2 : PR A B C E) (h3 : CR A D B C) :
    CO C D E := by
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h4'⟩ := id h2
  have h4 : NE A B := h4'.1
  have h11 : (CR A E B C) ∨ (CR A C E B) := by
    have hf : (¬((CR A E B C) ∨ (CR A C E B))) → False := by
      intro h5
      have h6 : (¬(CR A E B C)) ∧ (¬(CR A C E B)) := ⟨fun h => h5 (Or.inl h), fun h => h5 (Or.inr (h))⟩
      have h7 : ¬(CR A E B C) := h6.1
      have h8 : ¬(CR A C E B) := h6.2
      have h9 : PR A B E C := («lemma:parallelflip» A B C E h2).2.1
      have h10 : CR A C E B := «lemma:crisscross» A B E C h9 h7
      exact h8 h10
    exact Classical.byContradiction hf
  obtain ⟨M, h12⟩ := id h3
  have h13 : BE B M C := h12.2
  have h100 : CO C D E := by
    rcases h11 with h15 | h18
    · have h16 : CO C D E := «lemma:Playfairhelper» A B C D E h1 h2 h3 h15
      exact h16
    · obtain ⟨m, h19⟩ := id h18
      have h20 : BE A m C := h19.1
      have h21 : BE E m B := h19.2
      obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h22'⟩ := id h2
      have h22 : NE C E := h22'.2.1
      have h23 : NE E C := «lemma:inequalitysymmetric» C E h22
      obtain ⟨e, h24⟩ := «lemma:extension» E C E C h23 h23
      have h25 : BE E C e := h24.1
      have h26 : CO E C e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25))))
      have h27 : NE C e := («lemma:betweennotequal» E C e h25).1
      have h28 : NE e C := «lemma:inequalitysymmetric» C e h27
      have h29 : PR A B E C := («lemma:parallelflip» A B C E h2).2.1
      have h30 : PR A B e C := «lemma:collinearparallel» A B E C e h29 h26 h28
      have h31 : PR A B C e := («lemma:parallelflip» A B e C h30).2.1
      have h32 : NC A B C := («lemma:parallelNC» A B C e h31).1
      have h33 : NC B C A := («lemma:NCorder» A B C h32).2.1
      obtain ⟨H, h34⟩ := «postulate:Pasch-inner» B M C A m h13 h20 h33
      have h35 : NC A E C := («lemma:parallelNC» A B E C h29).2.1
      have h36 : CO E C e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25))))
      have h37 : CO C E e := («lemma:collinearorder» E C e h36).1
      have h38 : NC C E A := («lemma:NCorder» A E C h35).2.2.2.2
      have h39 : E = E := «cn:equalityreflexive» E
      have h40 : CO C E E := Or.inr (Or.inr (Or.inl h39))
      have h41 : NE E e := («lemma:betweennotequal» E C e h25).2.2
      have h42 : NC E e A := «lemma:NChelper» C E A E e h38 h40 h37 h41
      have h43 : BE A m C := h19.1
      have h44 : BE E C e := h24.1
      obtain ⟨F, h45⟩ := «postulate:Pasch-outer» A m C E e h43 h44 h42
      have h46 : BE A F e := h45.1
      have h47 : BE E m F := h45.2
      have h48 : BE e F A := «axiom:betweennesssymmetry» A F e h46
      have h49 : CO E m F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h47))))
      have h50 : CO E m B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21))))
      have h51 : CO m E F := («lemma:collinearorder» E m F h49).1
      have h52 : CO m E B := («lemma:collinearorder» E m B h50).1
      have h53 : NE E m := («lemma:betweennotequal» E m F h47).2.1
      have h54 : NE m E := «lemma:inequalitysymmetric» E m h53
      have h55 : CO E F B := «lemma:collinear4» m E F B h51 h52 h54
      have h56 : CO E B F := («lemma:collinearorder» E F B h55).2.2.2.1
      have h57 : NE e E := «lemma:inequalitysymmetric» E e h41
      have h58 : BE e F A := h48
      have h59 : E = E := «cn:equalityreflexive» E
      have h60 : CO e E E := Or.inr (Or.inr (Or.inl h59))
      have h61 : B = B := «cn:equalityreflexive» B
      have h62 : CO B B A := Or.inl h61
      have h63 : NE B A := «lemma:inequalitysymmetric» A B h4
      have h64 : PR A B E C := h29
      have h65 : PR A B C E := («lemma:parallelflip» A B E C h64).2.1
      have h66 : CO E C e := h26
      have h67 : CO C E e := («lemma:collinearorder» E C e h66).1
      have h68 : NE E e := h41
      have h69 : PR A B e E := «lemma:collinearparallel» A B C E e h65 h67 h57
      have h70 : PR e E A B := «lemma:parallelsymmetric» A B e E h69
      have h71 : PR e E B A := («lemma:parallelflip» e E A B h70).2.1
      obtain ⟨v11_U, v12_V, v13_u, v14_v, v15_X, h72'⟩ := id h71
      have h72 : ¬(ME e E B A) := h72'.2.2.2.2.2.2.2.2.1
      have h73 : BE E F B := «lemma:collinearbetween» e E E B B A F h60 h62 h57 h63 h57 h63 h72 h58 h56
      have h74 : BE B F E := «axiom:betweennesssymmetry» E F B h73
      have h75 : BE e C E := «axiom:betweennesssymmetry» E C e h44
      have h76 : NC B E C := («lemma:parallelNC» A B E C h64).2.2.1
      have h77 : NC E C B := («lemma:NCorder» B E C h76).2.1
      have h78 : CO E C e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h44))))
      have h79 : E = E := «cn:equalityreflexive» E
      have h80 : CO E C E := Or.inr (Or.inl h79)
      have h81 : NC E e B := «lemma:NChelper» E C B E e h77 h80 h78 h68
      have h82 : NC B E e := («lemma:NCorder» E e B h81).2.2.1
      obtain ⟨K, h83⟩ := «postulate:Pasch-inner» B F E e C h74 h75 h82
      have h84 : BE B K C := h83.1
      have h85 : BE e K F := h83.2
      have h86 : BE e F A := «axiom:betweennesssymmetry» A F e h46
      have h87 : BE e K A := «lemma:3.6b» e K F A h85 h86
      have h88 : BE A K e := «axiom:betweennesssymmetry» e K A h87
      have h89 : BE A K e := h88
      have h90 : BE B K C := h83.1
      have h91 : (BE A K e) ∧ (BE B K C) := ⟨h88, h84⟩
      have h92 : CR A e B C := ⟨K, h89, h90⟩
      have h93 : CO C D e := «lemma:Playfairhelper» A B C D e h1 h31 h3 h92
      have h94 : CO e C D := («lemma:collinearorder» C D e h93).2.2.1
      have h95 : CO e C E := («lemma:collinearorder» C E e h67).2.2.1
      have h96 : NE C e := («lemma:betweennotequal» E C e h44).1
      have h97 : NE e C := «lemma:inequalitysymmetric» C e h96
      have h98 : CO C D E := «lemma:collinear4» e C D E h94 h95 h97
      exact h98
  exact h100

end Euclid
