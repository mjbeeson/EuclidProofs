import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_6b
import EuclidAuto.L_3_7a
import EuclidAuto.L_3_7b
import EuclidAuto.L_III_02converse
import EuclidAuto.L_III_24A
import EuclidAuto.L_III_24B
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_radiiequal
import EuclidAuto.L_trichotomy1
import EuclidAuto.L_trichotomy2
import EuclidAuto.L_twosides
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.24» (J G P Q A B C K H R S D E F : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : CI K H R S) (h6 : ON D K) (h7 : ON E K) (h8 : ON F K) (h9 : EE A C D F) (h10 : EA A B C D E F) :
    ES A B C D E F := by
  have h11 : NC D E F := «lemma:equalanglesNC» A B C D E F h10
  have h13 : NC A B C := «lemma:equalanglesNC» D E F A B C (by bk)
  have h16 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h3
  have h17 : NE H E := «lemma:centernotoncircle» K H R S E h5 h7
  have h144 : EE P Q R S := by
    have hor : (CO A C G) ∨ (¬(CO A C G)) := Classical.byCases (fun h : CO A C G => Or.inl h) (fun h => Or.inr h)
    rcases hor with h20 | h129
    · have h127 : EE P Q R S := by
        have hor : (CO D F H) ∨ (¬(CO D F H)) := Classical.byCases (fun h : CO D F H => Or.inl h) (fun h => Or.inr h)
        rcases hor with h22 | h110
        · have h23 : NE G A := «lemma:centernotoncircle» J G P Q A h1 h2
          have h25 : NE H D := «lemma:centernotoncircle» K H R S D h5 h6
          have h27 : EE G A P Q := «axiom:circle-center-radius» J G P Q A h1 h2
          have h28 : EE H D R S := «axiom:circle-center-radius» K H R S D h5 h6
          have h29 : NE P Q := «axiom:nocollapse» G A P Q h23 h27
          have h30 : NE R S := «axiom:nocollapse» H D R S h25 h28
          have h33 : IC G J := ⟨G, P, Q, h1, Or.inl (show G = G by bk)⟩
          have h36 : IC H K := ⟨H, R, S, h5, Or.inl (show H = H by bk)⟩
          have h37 : BE A G C := «lemma:III.02converse» J G P Q A C G h1 h29 h2 h4 (by bk) h20 h33
          have h38 : BE D H F := «lemma:III.02converse» K H R S D F H h5 h30 h6 h8 (by bk) h22 h36
          have h39 : EE G A G C := «lemma:radiiequal» J G P Q A C h1 h2 h4
          have h40 : EE H D H F := «lemma:radiiequal» K H R S D F h5 h6 h8
          have h72 : ¬(LT G A H D) := by
            intro h41
            obtain ⟨X, h42⟩ := id h41
            have h45 : LT G C H D := «lemma:lessthancongruence2» G A H D G C h41 h39
            have h46 : LT G C H F := «lemma:lessthancongruence» G C H D H F h45 h40
            obtain ⟨Y, h47⟩ := id h46
            have h51 : BE X H F := «lemma:3.6a» D X H F (by bk) h38
            have h52 : BE X H Y := «axiom:innertransitivity» X H F Y h51 (by bk)
            have h54 : EE X Y A C := «cn:sumofparts» X H A G Y C (by bk) (by bk) h52 h37
            have h55 : BE D X Y := «lemma:3.7b» D X H Y (by bk) h52
            have h56 : BE X Y F := «lemma:3.7a» X H Y F h52 (by bk)
            have h57 : BE D X F := «lemma:3.6b» D X H F (by bk) h38
            have h59 : LT X Y X F := ⟨Y, h56, (show EE X Y X Y by bk)⟩
            have h62 : LT F X F D := ⟨X, (show BE F X D by bk), (show EE F X F X by bk)⟩
            have h63 : EE F X X F := «cn:equalityreverse» F X
            have h64 : LT X F F D := «lemma:lessthancongruence2» F X F D X F h62 h63
            have h65 : EE F D D F := «cn:equalityreverse» F D
            have h66 : LT X F D F := «lemma:lessthancongruence» X F F D D F h64 h65
            have h67 : LT X Y D F := «lemma:lessthantransitive» X Y X F D F h59 h66
            have h68 : LT A C D F := «lemma:lessthancongruence2» X Y D F A C h67 h54
            have h70 : LT A C A C := «lemma:lessthancongruence» A C D F A C h68 (by bk)
            have h71 : ¬(LT A C A C) := «lemma:trichotomy2» A C A C h70
            exact h71 h70
          have h104 : ¬(LT H D G A) := by
            intro h73
            obtain ⟨U, h74⟩ := id h73
            have h77 : LT H F G A := «lemma:lessthancongruence2» H D G A H F h73 h40
            have h78 : LT H F G C := «lemma:lessthancongruence» H F G A G C h77 h39
            obtain ⟨V, h79⟩ := id h78
            have h83 : BE U G C := «lemma:3.6a» A U G C (by bk) h37
            have h84 : BE U G V := «axiom:innertransitivity» U G C V h83 (by bk)
            have h86 : EE U V D F := «cn:sumofparts» U G D H V F (by bk) (by bk) h84 h38
            have h87 : BE A U V := «lemma:3.7b» A U G V (by bk) h84
            have h88 : BE U V C := «lemma:3.7a» U G V C h84 (by bk)
            have h89 : BE A U C := «lemma:3.6b» A U G C (by bk) h37
            have h91 : LT U V U C := ⟨V, h88, (show EE U V U V by bk)⟩
            have h94 : LT C U C A := ⟨U, (show BE C U A by bk), (show EE C U C U by bk)⟩
            have h95 : EE C U U C := «cn:equalityreverse» C U
            have h96 : LT U C C A := «lemma:lessthancongruence2» C U C A U C h94 h95
            have h97 : EE C A A C := «cn:equalityreverse» C A
            have h98 : LT U C A C := «lemma:lessthancongruence» U C C A A C h96 h97
            have h99 : LT U V A C := «lemma:lessthantransitive» U V U C A C h91 h98
            have h100 : LT D F A C := «lemma:lessthancongruence2» U V A C D F h99 h86
            have h102 : LT D F D F := «lemma:lessthancongruence» D F A C D F h100 (by bk)
            have h103 : ¬(LT D F D F) := «lemma:trichotomy2» D F D F h102
            exact h103 h102
          have h105 : EE G A H D := «lemma:trichotomy1» G A H D h72 h104 h23 h25
          have h107 : EE P Q H D := «lemma:congruencetransitive» P Q G A H D (by bk) h105
          have h108 : EE P Q R S := «lemma:congruencetransitive» P Q H D R S h107 h28
          exact h108
        · have h113 : NC D F H := by
            have hf : (CO D F H) → False := by
              intro h111
              exact (show ¬(CO D F H) by bk) h111
            exact nc_of_not_co hf
          have h115 : (SS H E D F) ∨ (OS H D F E) := «lemma:twosides» D F H E (by bk) h17 h113 (by bk)
          have h125 : EE P Q R S := by
            rcases h115 with h117 | h121
            · have h118 : EE R S P Q := «lemma:III.24A» K H R S D E F J G P Q A B C h5 h6 h7 h8 h1 h2 h3 h4 (by bk) (by bk) h117
              exact (show EE P Q R S by bk)
            · have h122 : EE R S P Q := «lemma:III.24B» K H R S D E F J G P Q A B C h5 h6 h7 h8 h1 h2 h3 h4 (by bk) (by bk) h121
              exact (show EE P Q R S by bk)
          exact h125
      exact h127
    · have h132 : NC A C G := by
        have hf : (CO A C G) → False := by
          intro h130
          exact (show ¬(CO A C G) by bk) h130
        exact nc_of_not_co hf
      have h134 : (SS G B A C) ∨ (OS G A C B) := «lemma:twosides» A C G B (by bk) h16 h132 (by bk)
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
