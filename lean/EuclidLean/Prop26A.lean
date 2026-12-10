import EuclidLean.Basic
import EuclidLean.L_angledistinct
import EuclidLean.L_angletrichotomy
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_ray4
import EuclidLean.L_raystrict
import EuclidLean.L_trichotomy1
import EuclidLean.Prop04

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
  have h10 : NE B A := «lemma:inequalitysymmetric» A B h9
  have h13 : NE B C := by
    intro h11
    have h12 : CO A B C := Or.inr (Or.inr (Or.inl h11))
    exact nc_co_false h6 h12
  have h14 : NE C B := «lemma:inequalitysymmetric» B C h13
  have h17 : NE A C := by
    intro h15
    have h16 : CO A B C := Or.inr (Or.inl h15)
    exact nc_co_false h6 h16
  have h18 : NE C A := «lemma:inequalitysymmetric» A C h17
  have h49 : ¬(LT D E A B) := by
    intro h19
    have h20 : EE A B B A := «cn:equalityreverse» A B
    have h21 : LT D E B A := «lemma:lessthancongruence» D E A B B A h19 h20
    obtain ⟨G, h22⟩ := id h21
    have h23 : BE B G A := h22.1
    have h24 : NE B G := («lemma:betweennotequal» B G A h23).2.1
    have h25 : EE B G D E := h22.2
    have h26 : EE B G E D := («lemma:congruenceflip» B G D E h25).2.2
    have h27 : RA B A G := «lemma:ray4» B G A (Or.inl h23) h10
    have h28 : C = C := «cn:equalityreflexive» C
    have h29 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h28)) h13
    have h30 : EE G C G C := «cn:congruencereflexive» G C
    have h31 : B = B := «cn:equalityreflexive» B
    have h32 : G = G := «cn:equalityreflexive» G
    have h33 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl h32)) h24
    have h34 : EE B G B G := «cn:congruencereflexive» B G
    have h35 : EE B C B C := «cn:congruencereflexive» B C
    have h36 : EA A B C G B C := ⟨G, C, G, C, h27, h29, h33, h29, h34, h35, h30, h6⟩
    have h37 : EA G B C A B C := «lemma:equalanglessymmetric» A B C G B C h36
    have h38 : EA G B C D E F := «lemma:equalanglestransitive» G B C A B C D E F h37 h3
    have h39 : (EE G C D F) ∧ (EA B G C E D F) ∧ (EA B C G E F D) := «proposition:04» B G E D C F h26 h5 h38
    have h40 : EA B C G E F D := h39.2.2
    have h41 : EA E F D B C A := «lemma:equalanglessymmetric» B C A E F D h4
    have h42 : EA B C G B C A := «lemma:equalanglestransitive» B C G E F D B C A h40 h41
    have h43 : EA B C A B C G := «lemma:equalanglessymmetric» B C G B C A h42
    have h44 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl h31)) h14
    have h45 : A = A := «cn:equalityreflexive» A
    have h46 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl h45)) h18
    have h47 : AO B C A B C A := ⟨B, G, A, h23, h44, h46, h43⟩
    have h48 : ¬(AO B C A B C A) := «lemma:angletrichotomy» B C A B C A h47
    exact h48 h47
  have h91 : ¬(LT A B D E) := by
    intro h50
    have h51 : EE D E E D := «cn:equalityreverse» D E
    have h52 : LT A B E D := «lemma:lessthancongruence» A B D E E D h50 h51
    obtain ⟨G, h53⟩ := id h52
    have h54 : BE E G D := h53.1
    have h55 : EE E G A B := h53.2
    have h56 : EE E G B A := («lemma:congruenceflip» E G A B h55).2.2
    have h57 : NE E D := («lemma:betweennotequal» E G D h54).2.2
    have h58 : RA E D G := «lemma:ray4» E G D (Or.inl h54) h57
    have h59 : D = D := «cn:equalityreflexive» D
    have h60 : F = F := «cn:equalityreflexive» F
    have h61 : NC D E F := h2
    have h64 : NE E F := by
      intro h62
      have h63 : CO D E F := Or.inr (Or.inr (Or.inl h62))
      exact nc_co_false h61 h63
    have h65 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl h60)) h64
    have h66 : EE G F G F := «cn:congruencereflexive» G F
    have h67 : E = E := «cn:equalityreflexive» E
    have h68 : G = G := «cn:equalityreflexive» G
    have h69 : NE E G := «lemma:raystrict» E D G h58
    have h70 : RA E G G := «lemma:ray4» E G G (Or.inr (Or.inl h68)) h69
    have h71 : EE E G E G := «cn:congruencereflexive» E G
    have h72 : EE E F E F := «cn:congruencereflexive» E F
    have h73 : EA D E F G E F := ⟨G, F, G, F, h58, h65, h70, h65, h71, h72, h66, h61⟩
    have h74 : EA G E F D E F := «lemma:equalanglessymmetric» D E F G E F h73
    have h75 : EA D E F A B C := «lemma:equalanglessymmetric» A B C D E F h3
    have h76 : EA G E F A B C := «lemma:equalanglestransitive» G E F D E F A B C h74 h75
    have h77 : EE E F B C := «lemma:congruencesymmetric» B C E F h5
    have h78 : (EE G F A C) ∧ (EA E G F B A C) ∧ (EA E F G B C A) := «proposition:04» E G B A F C h56 h77 h76
    have h79 : EA E F G B C A := h78.2.2
    have h80 : EA E F G E F D := «lemma:equalanglestransitive» E F G B C A E F D h79 h4
    have h81 : EA E F D E F G := «lemma:equalanglessymmetric» E F G E F D h80
    have h82 : NC E F G := «lemma:equalanglesNC» E F D E F G h81
    have h83 : EA E F G E F G := «lemma:equalanglesreflexive» E F G h82
    have h84 : NE E F := («lemma:angledistinct» E F G E F G h83).1
    have h85 : NE F E := «lemma:inequalitysymmetric» E F h84
    have h86 : RA F E E := «lemma:ray4» F E E (Or.inr (Or.inl h67)) h85
    have h87 : NE F D := («lemma:angledistinct» E F D E F G h81).2.1
    have h88 : RA F D D := «lemma:ray4» F D D (Or.inr (Or.inl h59)) h87
    have h89 : AO E F D E F D := ⟨E, G, D, h54, h86, h88, h81⟩
    have h90 : ¬(AO E F D E F D) := «lemma:angletrichotomy» E F D E F D h89
    exact h90 h89
  have h95 : NE D E := by
    intro h92
    have h93 : CO D E F := Or.inl h92
    have h94 : NC D E F := h2
    exact nc_co_false h94 h93
  have h96 : NE D E := h95
  have h97 : EE A B D E := «lemma:trichotomy1» A B D E h91 h49 h9 h96
  have h98 : EE B A E D := («lemma:congruenceflip» A B D E h97).1
  have h99 : (EE A C D F) ∧ (EA B A C E D F) ∧ (EA B C A E F D) := «proposition:04» B A E D C F h98 h5 h3
  have h100 : EE A C D F := h99.1
  have h101 : EA B A C E D F := h99.2.1
  have h102 : (EE A B D E) ∧ (EE A C D F) ∧ (EA B A C E D F) := ⟨h97, h100, h101⟩
  exact h102

end Euclid
