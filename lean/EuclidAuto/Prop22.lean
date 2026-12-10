import EuclidAuto.Basic
import EuclidAuto.L_3_7a
import EuclidAuto.L_3_7b
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_layoff
import EuclidAuto.L_layoffunique
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_lessthannotequal
import EuclidAuto.L_ondiameter
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_subtractequals
import EuclidAuto.L_together
import EuclidAuto.L_trichotomy2
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:22» (A a B b C c F E : 𝕄) (h1 : TG A a B b C c) (h2 : TG A a C c B b) (h3 : TG B b C c A a) (h4 : NE F E) :
    ∃ X Y, (EE F X B b) ∧ (EE F Y A a) ∧ (EE X Y C c) ∧ (RA F E X) ∧ (TR F X Y) := by
  obtain ⟨P, h5⟩ := id h1
  have h11 : NE B b := «axiom:nocollapse» a P B b (by bk) (by bk)
  have h12 : NE C c := («lemma:lessthannotequal» C c A P (by bk)).1
  obtain ⟨G, h13⟩ := «lemma:layoff» F E B b h4 h11
  have h17 : NE F G := «axiom:nocollapse» B b F G h11 (by bk)
  obtain ⟨H, h19⟩ := «lemma:extension» F G C c h17 h12
  obtain ⟨D, h21⟩ := «lemma:extension» G F A a (by bk) (by bk)
  obtain ⟨L, h28⟩ := «postulate:Euclid3» F D (by bk)
  obtain ⟨R, h29⟩ := «postulate:Euclid3» G H (by bk)
  have h31 : ON H R := ⟨G, H, G, h29, (show EE G H G H by bk), (show NE G H by bk)⟩
  have h36 : LT D F F H := («lemma:together» B b C c A a F G H D F (by bk) (by bk) (by bk) (by bk) (by bk)).1
  obtain ⟨M, h37⟩ := id h36
  have h41 : EE F M A a := «lemma:congruencetransitive» F M D F A a (by bk) (by bk)
  have h44 : EE F M F D := «cn:congruencetransitive» A a F M F D (by bk) (by bk)
  have h45 : OC H L := ⟨M, F, F, D, h28, (show BE F M H by bk), h44⟩
  have h51 : LT C c D G := («lemma:together» A a B b C c D F G C c (by bk) (by bk) (by bk) (by bk) (by bk)).1
  have h52 : EE D G G D := «cn:equalityreverse» D G
  have h53 : LT C c G D := «lemma:lessthancongruence» C c D G G D h51 h52
  obtain ⟨N, h54⟩ := id h53
  have h58 : BE D F H := «lemma:3.7b» D F G H (by bk) (by bk)
  have h60 : BE D F M := «axiom:innertransitivity» D F H M h58 (by bk)
  obtain ⟨J, h64⟩ := «lemma:extension» F M C c (by bk) h12
  have h67 : BE D F J := «lemma:3.7b» D F M J (by bk) (by bk)
  have h72 : (LT F G F J) ∧ (NE A a) ∧ (NE C c) ∧ (NE B b) := «lemma:together» A a C c B b F M J F G (by bk) (by bk) (by bk) (by bk) (by bk)
  obtain ⟨Q, h74⟩ := (show LT F G F J by bk)
  have h78 : RA F J Q := «lemma:ray4» F Q J (Or.inl (show BE F Q J by bk)) (by bk)
  have h81 : RA F G J := ⟨D, (show BE D F J by bk), (show BE D F G by bk)⟩
  have h82 : RA F J G := «lemma:ray5» F G J h81
  have h83 : Q = G := «lemma:layoffunique» F J Q G h78 h82 (by bk)
  have h85 : BE F G J := by have hr := (show BE F Q J by bk); subst h83; exact hr
  have h87 : BE D G J := «lemma:3.7a» D F G J (by bk) h85
  have h91 : EE G N M J := «lemma:congruencetransitive» G N C c M J (by bk) (by bk)
  have h93 : BE D M J := «lemma:3.7a» D F M J (by bk) (by bk)
  have h95 : BE D N M := «lemma:subtractequals» D N G M J (by bk) h93 (by bk) h87
  have h100 : IC N L := «lemma:ondiameter» L F F D D M N h28 (by bk) h44 (by bk) h95
  have h103 : EE G N G H := «cn:congruencetransitive» C c G N G H (by bk) (by bk)
  have h104 : ON N R := ⟨G, H, G, h29, h103, (show NE G H by bk)⟩
  obtain ⟨K, h107⟩ := «postulate:circle-circle» L F F D N H R G G H h28 h100 (by bk) h29 h104 (by bk)
  have h110 : EE F K F D := «axiom:circle-center-radius» L F F D K h28 (by bk)
  have h111 : EE F K A a := «lemma:congruencetransitive» F K F D A a h110 (by bk)
  have h112 : EE G K G H := «axiom:circle-center-radius» R G G H K h29 (by bk)
  have h113 : EE G K C c := «lemma:congruencetransitive» G K G H C c h112 (by bk)
  have h200 : NC F G K := by
    have hf : (CO F G K) → False := by
      intro h114
      have h115 : (F = G) ∨ (F = K) ∨ (G = K) ∨ (BE G F K) ∨ (BE F G K) ∨ (BE F K G) := h114
      have h199 : NC F G K := by
        rcases h115 with h117 | h122 | h130 | h138 | h160 | h180
        · have h120 : NC F G K := by
            have hf : (CO F G K) → False := by
              intro h118
              exact (show NE F G by bk) h117
            exact nc_of_not_co hf
          exact h120
        · have h128 : NC F G K := by
            have hf : (CO F G K) → False := by
              intro h126
              have h127 : NE F K := «axiom:nocollapse» A a F K (by bk) (by bk)
              exact h127 h122
            exact nc_of_not_co hf
          exact h128
        · have h136 : NC F G K := by
            have hf : (CO F G K) → False := by
              intro h133
              have h135 : NE G K := «axiom:nocollapse» C c G K (by bk) (by bk)
              exact h135 h130
            exact nc_of_not_co hf
          exact h136
        · obtain ⟨S, h144⟩ := (show TG A a B b C c by bk)
          have h148 : EE a S F G := «lemma:congruencetransitive» a S B b F G (by bk) (by bk)
          have h151 : EE A S K G := «cn:sumofparts» A a K F S G (by bk) h148 (by bk) (by bk)
          have h153 : LT C c G K := «lemma:lessthancongruence» C c A S G K (by bk) (by bk)
          have h155 : LT G K G K := «lemma:lessthancongruence2» C c G K G K h153 (by bk)
          have h158 : NC F G K := by
            have hf : (CO F G K) → False := by
              intro h156
              have h157 : ¬(LT G K G K) := «lemma:trichotomy2» G K G K h155
              exact h157 h155
            exact nc_of_not_co hf
          exact h158
        · obtain ⟨S, h165⟩ := (show TG B b C c A a by bk)
          have h170 : EE G K b S := «lemma:congruencetransitive» G K C c b S (by bk) (by bk)
          have h171 : EE F K B S := «cn:sumofparts» F G B b K S (by bk) h170 h160 (by bk)
          have h173 : LT F K B S := «lemma:lessthancongruence2» A a B S F K (by bk) (by bk)
          have h175 : LT F K F K := «lemma:lessthancongruence» F K B S F K h173 (by bk)
          have h178 : NC F G K := by
            have hf : (CO F G K) → False := by
              intro h176
              have h177 : ¬(LT F K F K) := «lemma:trichotomy2» F K F K h175
              exact h177 h175
            exact nc_of_not_co hf
          exact h178
        · obtain ⟨S, h184⟩ := (show TG A a C c B b by bk)
          have h188 : LT F G A S := «lemma:lessthancongruence2» B b A S F G (by bk) (by bk)
          have h190 : EE G K a S := «lemma:congruencetransitive» G K C c a S (by bk) (by bk)
          have h192 : EE F G A S := «cn:sumofparts» F K A a G S (by bk) (by bk) h180 (by bk)
          have h194 : LT F G F G := «lemma:lessthancongruence» F G A S F G h188 (by bk)
          have h197 : NC F G K := by
            have hf : (CO F G K) → False := by
              intro h195
              have h196 : ¬(LT F G F G) := «lemma:trichotomy2» F G F G h194
              exact h196 h194
            exact nc_of_not_co hf
          exact h197
      exact nc_co_false h199 h114
    exact nc_of_not_co hf
  have h201 : TR F G K := h200
  exact ⟨G, K, (show (EE F G B b) ∧ (EE F K A a) ∧ (EE G K C c) ∧ (RA F E G) ∧ (TR F G K) by bk)⟩

end Euclid
