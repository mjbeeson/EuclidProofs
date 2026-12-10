import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_crossimpliesopposite
import EuclidLean.L_diagonalsmeet
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_parallelflip
import EuclidLean.L_ray4
import EuclidLean.Prop26A
import EuclidLean.Prop29B
import EuclidLean.Prop34

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:diagonalsbisect» (A B C D : 𝕄) (h1 : PG A B C D) :
    ∃ X, (MI A X C) ∧ (MI B X D) := by
  obtain ⟨M, h2⟩ := «lemma:diagonalsmeet» A B C D h1
  have h3 : BE A M C := h2.1
  have h4 : BE B M D := h2.2
  have h5 : (PR A B C D) ∧ (PR A D B C) := h1
  have h6 : NE A C := («lemma:betweennotequal» A M C h3).2.2
  have h7 : NE B D := («lemma:betweennotequal» B M D h4).2.2
  have h8 : CR A C B D := ⟨M, h3, h4⟩
  have h9 : PR A B C D := h1.1
  have h10 : PR A B D C := («lemma:parallelflip» A B C D h9).2.1
  have h11 : NC A B D := («lemma:parallelNC» A B D C h10).1
  have h12 : OS A B D C := («lemma:crossimpliesopposite» A C B D h8 h11).1
  have h13 : PR B A D C := («lemma:parallelflip» A B D C h10).1
  have h14 : BE C M A := «axiom:betweennesssymmetry» A M C h3
  have h15 : BE D M B := «axiom:betweennesssymmetry» B M D h4
  have h16 : CR B D A C := ⟨M, h4, h3⟩
  have h17 : NC A B C := («lemma:parallelNC» A B C D h9).1
  have h18 : NC B A C := («lemma:NCorder» A B C h17).1
  have h19 : OS B A C D := («lemma:crossimpliesopposite» B D A C h16 h18).1
  have h20 : EE A B D C := («proposition:34» A B C D h1).2.1
  have h21 : EE A B C D := («lemma:congruenceflip» A B D C h20).2.2
  have h29 : NC M A B := by
    have hf : (CO M A B) → False := by
      intro h22
      have h23 : CO A M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
      have h24 : CO M A C := («lemma:collinearorder» A M C h23).1
      have h25 : NE A M := («lemma:betweennotequal» A M C h3).2.1
      have h26 : NE M A := «lemma:inequalitysymmetric» A M h25
      have h27 : CO A B C := «lemma:collinear4» M A B C h22 h24 h26
      have h28 : NC A B C := («lemma:parallelNC» A B C D h9).1
      exact nc_co_false h28 h27
    exact nc_of_not_co hf
  have h30 : TR M A B := h29
  have h38 : NC M C D := by
    have hf : (CO M C D) → False := by
      intro h31
      have h32 : CO A M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
      have h33 : CO M C A := («lemma:collinearorder» A M C h32).2.1
      have h34 : NE M C := («lemma:betweennotequal» A M C h3).1
      have h35 : CO C D A := «lemma:collinear4» M C D A h31 h33 h34
      have h36 : CO A C D := («lemma:collinearorder» C D A h35).2.2.1
      have h37 : NC A C D := («lemma:parallelNC» A B C D h9).2.1
      exact nc_co_false h37 h36
    exact nc_of_not_co hf
  have h39 : TR M C D := h38
  have h40 : EE A B C D := h21
  have h41 : PR A B C D := h5.1
  have h42 : PR B A C D := («lemma:parallelflip» A B C D h41).1
  have h43 : OS B A C D := h19
  have h44 : EA B A C A C D := «proposition:29B» B A C D h42 h43
  have h45 : EA B A C B A C := «lemma:equalanglesreflexive» B A C h18
  have h46 : RA A C M := «lemma:ray4» A M C (Or.inl h3) h6
  have h47 : B = B := «cn:equalityreflexive» B
  have h48 : NC A B C := («lemma:parallelNC» A B C D h41).1
  have h49 : NE A B := («lemma:NCdistinct» A B C h48).1
  have h50 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h47)) h49
  have h51 : EA B A C B A M := «lemma:equalangleshelper» B A C B A C B M h45 h50 h46
  have h52 : EA B A M B A C := «lemma:equalanglessymmetric» B A C B A M h51
  have h53 : EA B A M A C D := «lemma:equalanglestransitive» B A M B A C A C D h52 h44
  have h54 : D = D := «cn:equalityreflexive» D
  have h55 : NC A C D := («lemma:parallelNC» A B C D h41).2.1
  have h56 : NE C D := («lemma:NCdistinct» A C D h55).2.1
  have h57 : NE C A := («lemma:NCdistinct» A C D h55).2.2.2.1
  have h58 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl h54)) h56
  have h59 : RA C A M := «lemma:ray4» C M A (Or.inl h14) h57
  have h60 : EA A C D A C D := «lemma:equalanglesreflexive» A C D h55
  have h61 : EA A C D M C D := «lemma:equalangleshelper» A C D A C D M D h60 h59 h58
  have h62 : EA B A M M C D := «lemma:equalanglestransitive» B A M A C D M C D h53 h61
  have h63 : NC A C D := («lemma:parallelNC» A B C D h41).2.1
  have h64 : CO A M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h65 : CO A C M := («lemma:collinearorder» A M C h64).2.2.2.1
  have h66 : C = C := «cn:equalityreflexive» C
  have h67 : CO A C C := Or.inr (Or.inr (Or.inl h66))
  have h68 : NE M C := («lemma:betweennotequal» A M C h3).1
  have h69 : NC M C D := «lemma:NChelper» A C D M C h63 h65 h67 h68
  have h70 : EA M C D D C M := «lemma:ABCequalsCBA» M C D h69
  have h71 : EA B A M D C M := «lemma:equalanglestransitive» B A M M C D D C M h62 h70
  have h72 : PR A B D C := («lemma:parallelflip» B A D C h13).1
  have h73 : OS A B D C := h12
  have h74 : EA A B D B D C := «proposition:29B» A B D C h72 h73
  have h75 : EA A B D A B D := «lemma:equalanglesreflexive» A B D h11
  have h76 : RA B D M := «lemma:ray4» B M D (Or.inl h4) h7
  have h77 : A = A := «cn:equalityreflexive» A
  have h78 : NC B A D := («lemma:parallelNC» B A D C h13).1
  have h79 : NE B A := («lemma:NCdistinct» B A D h78).1
  have h80 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h77)) h79
  have h81 : EA A B D A B M := «lemma:equalangleshelper» A B D A B D A M h75 h80 h76
  have h82 : EA A B M A B D := «lemma:equalanglessymmetric» A B D A B M h81
  have h83 : EA A B M B D C := «lemma:equalanglestransitive» A B M A B D B D C h82 h74
  have h84 : C = C := «cn:equalityreflexive» C
  have h85 : NC B D C := («lemma:parallelNC» B A D C h13).2.1
  have h86 : NE D C := («lemma:NCdistinct» B D C h85).2.1
  have h87 : NE D B := («lemma:NCdistinct» B D C h85).2.2.2.1
  have h88 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl h84)) h86
  have h89 : RA D B M := «lemma:ray4» D M B (Or.inl h15) h87
  have h90 : EA B D C B D C := «lemma:equalanglesreflexive» B D C h85
  have h91 : EA B D C M D C := «lemma:equalangleshelper» B D C B D C M C h90 h89 h88
  have h92 : EA A B M M D C := «lemma:equalanglestransitive» A B M B D C M D C h83 h91
  have h93 : NC B D C := («lemma:parallelNC» B A D C h13).2.1
  have h94 : CO B M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  have h95 : CO B D M := («lemma:collinearorder» B M D h94).2.2.2.1
  have h96 : D = D := «cn:equalityreflexive» D
  have h97 : CO B D D := Or.inr (Or.inr (Or.inl h96))
  have h98 : NE M D := («lemma:betweennotequal» B M D h4).1
  have h99 : NC M D C := «lemma:NChelper» B D C M D h93 h95 h97 h98
  have h100 : EA M D C C D M := «lemma:ABCequalsCBA» M D C h99
  have h101 : EA A B M C D M := «lemma:equalanglestransitive» A B M M D C C D M h92 h100
  have h102 : EA M A B M C D := «lemma:equalanglesflip» B A M D C M h71
  have h103 : (EE M A M C) ∧ (EE M B M D) ∧ (EA A M B C M D) := «proposition:26A» M A B M C D h30 h39 h102 h101 h40
  have h104 : EE M A M C := h103.1
  have h105 : EE M B M D := h103.2.1
  have h106 : EE A M M C := («lemma:congruenceflip» M A M C h104).2.1
  have h107 : EE B M M D := («lemma:congruenceflip» M B M D h105).2.1
  have h108 : MI A M C := ⟨h3, h106⟩
  have h109 : MI B M D := ⟨h4, h107⟩
  have h110 : (MI A M C) ∧ (MI B M D) := ⟨h108, h109⟩
  exact ⟨M, h110⟩

end Euclid
