import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_6b
import EuclidLean.L_3_7a
import EuclidLean.L_3_7b
import EuclidLean.L_III_02converse
import EuclidLean.L_III_24A
import EuclidLean.L_III_24B
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_centernotoncircle
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_lessthantransitive
import EuclidLean.L_radiiequal
import EuclidLean.L_trichotomy1
import EuclidLean.L_trichotomy2
import EuclidLean.L_twosides

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.24» (J G P Q A B C K H R S D E F : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : CI K H R S) (h6 : ON D K) (h7 : ON E K) (h8 : ON F K) (h9 : EE A C D F) (h10 : EA A B C D E F) :
    ES A B C D E F := by
  have h11 : NC D E F := «lemma:equalanglesNC» A B C D E F h10
  have h12 : EA D E F A B C := «lemma:equalanglessymmetric» A B C D E F h10
  have h13 : NC A B C := «lemma:equalanglesNC» D E F A B C h12
  have h14 : NE A C := («lemma:NCdistinct» A B C h13).2.2.1
  have h15 : NE D F := («lemma:NCdistinct» D E F h11).2.2.1
  have h16 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h3
  have h17 : NE H E := «lemma:centernotoncircle» K H R S E h5 h7
  have h18 : EE D F A C := «lemma:congruencesymmetric» A C D F h9
  have h144 : EE P Q R S := by
    have hor : (CO A C G) ∨ (¬(CO A C G)) := Classical.byCases (fun h : CO A C G => Or.inl h) (fun h => Or.inr h)
    rcases hor with h20 | h129
    · have h127 : EE P Q R S := by
        have hor : (CO D F H) ∨ (¬(CO D F H)) := Classical.byCases (fun h : CO D F H => Or.inl h) (fun h => Or.inr h)
        rcases hor with h22 | h110
        · have h23 : NE G A := «lemma:centernotoncircle» J G P Q A h1 h2
          have h24 : NE A G := «lemma:inequalitysymmetric» G A h23
          have h25 : NE H D := «lemma:centernotoncircle» K H R S D h5 h6
          have h26 : NE D H := «lemma:inequalitysymmetric» H D h25
          have h27 : EE G A P Q := «axiom:circle-center-radius» J G P Q A h1 h2
          have h28 : EE H D R S := «axiom:circle-center-radius» K H R S D h5 h6
          have h29 : NE P Q := «axiom:nocollapse» G A P Q h23 h27
          have h30 : NE R S := «axiom:nocollapse» H D R S h25 h28
          have h31 : G = G := «cn:equalityreflexive» G
          have h32 : (G = G) ∨ (LT G G P Q) := Or.inl h31
          have h33 : IC G J := ⟨G, P, Q, h1, Or.inl h31⟩
          have h34 : H = H := «cn:equalityreflexive» H
          have h35 : (H = H) ∨ (LT H H R S) := Or.inl h34
          have h36 : IC H K := ⟨H, R, S, h5, Or.inl h34⟩
          have h37 : BE A G C := «lemma:III.02converse» J G P Q A C G h1 h29 h2 h4 h14 h20 h33
          have h38 : BE D H F := «lemma:III.02converse» K H R S D F H h5 h30 h6 h8 h15 h22 h36
          have h39 : EE G A G C := «lemma:radiiequal» J G P Q A C h1 h2 h4
          have h40 : EE H D H F := «lemma:radiiequal» K H R S D F h5 h6 h8
          have h72 : ¬(LT G A H D) := by
            intro h41
            obtain ⟨X, h42⟩ := id h41
            have h43 : BE H X D := h42.1
            have h44 : EE H X G A := h42.2
            have h45 : LT G C H D := «lemma:lessthancongruence2» G A H D G C h41 h39
            have h46 : LT G C H F := «lemma:lessthancongruence» G C H D H F h45 h40
            obtain ⟨Y, h47⟩ := id h46
            have h48 : BE H Y F := h47.1
            have h49 : EE H Y G C := h47.2
            have h50 : BE D X H := «axiom:betweennesssymmetry» H X D h43
            have h51 : BE X H F := «lemma:3.6a» D X H F h50 h38
            have h52 : BE X H Y := «axiom:innertransitivity» X H F Y h51 h48
            have h53 : EE X H A G := («lemma:congruenceflip» H X G A h44).1
            have h54 : EE X Y A C := «cn:sumofparts» X H A G Y C h53 h49 h52 h37
            have h55 : BE D X Y := «lemma:3.7b» D X H Y h50 h52
            have h56 : BE X Y F := «lemma:3.7a» X H Y F h52 h48
            have h57 : BE D X F := «lemma:3.6b» D X H F h50 h38
            have h58 : EE X Y X Y := «cn:congruencereflexive» X Y
            have h59 : LT X Y X F := ⟨Y, h56, h58⟩
            have h60 : BE F X D := «axiom:betweennesssymmetry» D X F h57
            have h61 : EE F X F X := «cn:congruencereflexive» F X
            have h62 : LT F X F D := ⟨X, h60, h61⟩
            have h63 : EE F X X F := «cn:equalityreverse» F X
            have h64 : LT X F F D := «lemma:lessthancongruence2» F X F D X F h62 h63
            have h65 : EE F D D F := «cn:equalityreverse» F D
            have h66 : LT X F D F := «lemma:lessthancongruence» X F F D D F h64 h65
            have h67 : LT X Y D F := «lemma:lessthantransitive» X Y X F D F h59 h66
            have h68 : LT A C D F := «lemma:lessthancongruence2» X Y D F A C h67 h54
            have h69 : EE D F A C := «lemma:congruencesymmetric» A C D F h9
            have h70 : LT A C A C := «lemma:lessthancongruence» A C D F A C h68 h69
            have h71 : ¬(LT A C A C) := «lemma:trichotomy2» A C A C h70
            exact h71 h70
          have h104 : ¬(LT H D G A) := by
            intro h73
            obtain ⟨U, h74⟩ := id h73
            have h75 : BE G U A := h74.1
            have h76 : EE G U H D := h74.2
            have h77 : LT H F G A := «lemma:lessthancongruence2» H D G A H F h73 h40
            have h78 : LT H F G C := «lemma:lessthancongruence» H F G A G C h77 h39
            obtain ⟨V, h79⟩ := id h78
            have h80 : BE G V C := h79.1
            have h81 : EE G V H F := h79.2
            have h82 : BE A U G := «axiom:betweennesssymmetry» G U A h75
            have h83 : BE U G C := «lemma:3.6a» A U G C h82 h37
            have h84 : BE U G V := «axiom:innertransitivity» U G C V h83 h80
            have h85 : EE U G D H := («lemma:congruenceflip» G U H D h76).1
            have h86 : EE U V D F := «cn:sumofparts» U G D H V F h85 h81 h84 h38
            have h87 : BE A U V := «lemma:3.7b» A U G V h82 h84
            have h88 : BE U V C := «lemma:3.7a» U G V C h84 h80
            have h89 : BE A U C := «lemma:3.6b» A U G C h82 h37
            have h90 : EE U V U V := «cn:congruencereflexive» U V
            have h91 : LT U V U C := ⟨V, h88, h90⟩
            have h92 : BE C U A := «axiom:betweennesssymmetry» A U C h89
            have h93 : EE C U C U := «cn:congruencereflexive» C U
            have h94 : LT C U C A := ⟨U, h92, h93⟩
            have h95 : EE C U U C := «cn:equalityreverse» C U
            have h96 : LT U C C A := «lemma:lessthancongruence2» C U C A U C h94 h95
            have h97 : EE C A A C := «cn:equalityreverse» C A
            have h98 : LT U C A C := «lemma:lessthancongruence» U C C A A C h96 h97
            have h99 : LT U V A C := «lemma:lessthantransitive» U V U C A C h91 h98
            have h100 : LT D F A C := «lemma:lessthancongruence2» U V A C D F h99 h86
            have h101 : EE A C D F := «lemma:congruencesymmetric» D F A C h18
            have h102 : LT D F D F := «lemma:lessthancongruence» D F A C D F h100 h101
            have h103 : ¬(LT D F D F) := «lemma:trichotomy2» D F D F h102
            exact h103 h102
          have h105 : EE G A H D := «lemma:trichotomy1» G A H D h72 h104 h23 h25
          have h106 : EE P Q G A := «lemma:congruencesymmetric» G A P Q h27
          have h107 : EE P Q H D := «lemma:congruencetransitive» P Q G A H D h106 h105
          have h108 : EE P Q R S := «lemma:congruencetransitive» P Q H D R S h107 h28
          exact h108
        · have h113 : NC D F H := by
            have hf : (CO D F H) → False := by
              intro h111
              have h112 : ¬(CO D F H) := h110
              exact h112 h111
            exact nc_of_not_co hf
          have h114 : NC D F E := («lemma:NCorder» D E F h11).2.2.2.1
          have h115 : (SS H E D F) ∨ (OS H D F E) := «lemma:twosides» D F H E h15 h17 h113 h114
          have h125 : EE P Q R S := by
            rcases h115 with h117 | h121
            · have h118 : EE R S P Q := «lemma:III.24A» K H R S D E F J G P Q A B C h5 h6 h7 h8 h1 h2 h3 h4 h18 h12 h117
              have h119 : EE P Q R S := «lemma:congruencesymmetric» R S P Q h118
              exact h119
            · have h122 : EE R S P Q := «lemma:III.24B» K H R S D E F J G P Q A B C h5 h6 h7 h8 h1 h2 h3 h4 h18 h12 h121
              have h123 : EE P Q R S := «lemma:congruencesymmetric» R S P Q h122
              exact h123
          exact h125
      exact h127
    · have h132 : NC A C G := by
        have hf : (CO A C G) → False := by
          intro h130
          have h131 : ¬(CO A C G) := h129
          exact h131 h130
        exact nc_of_not_co hf
      have h133 : NC A C B := («lemma:NCorder» A B C h13).2.2.2.1
      have h134 : (SS G B A C) ∨ (OS G A C B) := «lemma:twosides» A C G B h14 h16 h132 h133
      have h142 : EE P Q R S := by
        rcases h134 with h136 | h139
        · have h137 : EE P Q R S := «lemma:III.24A» J G P Q A B C K H R S D E F h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h136
          exact h137
        · have h140 : EE P Q R S := «lemma:III.24B» J G P Q A B C K H R S D E F h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h139
          exact h140
      exact h142
  have h145 : ES A B C D E F := ⟨J, G, P, Q, K, H, R, S, h1, h2, h3, h4, h5, h6, h7, h8, h144, h9, h10⟩
  exact h145

end Euclid
