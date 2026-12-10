import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_EuclidOriginal
import EuclidAuto.L_NChelper
import EuclidAuto.L_acuteplusright
import EuclidAuto.L_anglesofrightareacute
import EuclidAuto.L_anglesumcommutative
import EuclidAuto.L_collinear5
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_equaltorightisright
import EuclidAuto.L_extension
import EuclidAuto.L_legsmallerhypotenuse
import EuclidAuto.L_lessthanbetween
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_radiiequal
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_sameside2
import EuclidAuto.Prop04
import EuclidAuto.Prop08
import EuclidAuto.Prop10
import EuclidAuto.Prop11B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:IV.3A» (J K P Q A B : 𝕄) (h1 : CI J K P Q) (h2 : ON A J) (h3 : ON B J) (h4 : NC A K B) :
    ∃ M X, (RR K A M) ∧ (RR K B M) ∧ (BE A X B) ∧ (BE K X M) ∧ (EA A M K B M K) ∧ (RR A X K) := by
  have h10 : EE K A K B := «lemma:radiiequal» J K P Q A B h1 h2 h3
  obtain ⟨X, h12⟩ := «proposition:10» A B (by bk)
  have h18 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h19 : CO A X B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A X B by bk)))))
  have h22 : NC A X K := «lemma:NChelper» A B K A X (by bk) h18 (by bk) (by bk)
  have h24 : RR A X K := ⟨B, (show BE A X B by bk), (show EE A X B X by bk), (show EE A K B K by bk), (show NE X K by bk)⟩
  have h25 : (AC X A K) ∧ (AC X K A) ∧ (AC K A X) ∧ (AC A K X) := «lemma:anglesofrightareacute» A X K h24
  obtain ⟨a, h27⟩ := «lemma:extension» K A K A (by bk) (by bk)
  obtain ⟨b, h29⟩ := «lemma:extension» B A B A (by bk) (by bk)
  have h31 : CO K A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h33 : OS B K A b := ⟨A, (show BE B A b by bk), h31, (show NC K A B by bk)⟩
  have h34 : OS b K A B := «lemma:oppositesidesymmetric» B K A b h33
  obtain ⟨c, h35⟩ := id h34
  have h38 : CO K A K := Or.inr (Or.inl (show K = K by bk))
  have h39 : CO K A a := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K A a by bk)))))
  have h41 : NC K a b := «lemma:NChelper» K A b K a (by bk) h38 h39 (by bk)
  obtain ⟨t, h42⟩ := «proposition:11B» K A a b (by bk) h41
  obtain ⟨u, h45⟩ := (show OS t K a b by bk)
  have h50 : NC K a B := «lemma:NChelper» K A B K a (by bk) h38 h39 (by bk)
  have h51 : SS t B K a := ⟨b, u, A, (show CO K a u by bk), (show CO K a A by bk), (show BE t u b by bk), (show BE B A b by bk), (show NC K a t by bk), h50⟩
  have h53 : RA A B X := «lemma:ray4» A X B (Or.inl (show BE A X B by bk)) (by bk)
  have h54 : SS t X K a := «lemma:sameside2» t B K a A X h51 h39 h53
  have h55 : NC K A t := «lemma:rightangleNC» K A t (by bk)
  obtain ⟨s, h58⟩ := «lemma:extension» t A t A (by bk) (by bk)
  have h61 : OS t K a s := ⟨A, (show BE t A s by bk), (show CO K a A by bk), (show NC K a t by bk)⟩
  have h63 : OS X K a s := «lemma:planeseparation» X t K a s (by bk) h61
  have h64 : OS s K a X := «lemma:oppositesidesymmetric» X K a s h63
  obtain ⟨z, h65⟩ := id h64
  have h69 : CO K a K := Or.inr (Or.inl (show K = K by bk))
  have h70 : CO A z K := «lemma:collinear5» K a A z K (by bk) (by bk) (by bk) h69
  have h72 : NC A K s := «lemma:NChelper» K a s A K (by bk) (by bk) h69 (by bk)
  have h73 : OS s A K X := ⟨z, (show BE s z X by bk), (show CO A K z by bk), h72⟩
  obtain ⟨k, h74⟩ := «lemma:extension» X K X K (by bk) (by bk)
  have h77 : RR t A K := «lemma:8.2» K A t (by bk)
  obtain ⟨f, g, h, h78⟩ := «lemma:acuteplusright» A K X t A K (by bk) h77
  have h79 : AS t A K A K X f g h := («lemma:anglesumcommutative» A K X t A K f g h h78).2
  obtain ⟨M, h80⟩ := «lemma:EuclidOriginal» s A t k K X f g h (by bk) (by bk) h73 h79
  have h83 : RA A t M := ⟨s, (show BE s A M by bk), (show BE s A t by bk)⟩
  have h84 : RR K A M := «lemma:8.3» K A t M (by bk) h83
  have h85 : RA K X M := ⟨k, (show BE k K M by bk), (show BE k K X by bk)⟩
  have h86 : (LT A X A K) ∧ (LT X K A K) := «lemma:legsmallerhypotenuse» A X K h24
  have h88 : (LT K A K M) ∧ (LT A M K M) := «lemma:legsmallerhypotenuse» K A M h84
  have h90 : EE A K K A := «cn:equalityreverse» A K
  have h91 : LT X K K A := «lemma:lessthancongruence» X K A K K A (by bk) h90
  have h92 : LT X K K M := «lemma:lessthantransitive» X K K A K M h91 (by bk)
  have h93 : EE X K K X := «cn:equalityreverse» X K
  have h94 : LT K X K M := «lemma:lessthancongruence2» X K K M K X h92 h93
  have h95 : BE K X M := «lemma:lessthanbetween» K X M h94 h85
  have h97 : TR K A X := (show NC K A X by bk)
  have h99 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h101 : NC X B K := «lemma:NChelper» A B K X B (by bk) (by bk) h99 (by bk)
  have h103 : TR K B X := (show NC K B X by bk)
  have h105 : EA A K X B K X := («proposition:08» K A X K B X h97 h103 h10 (by bk) (by bk)).1
  have h108 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h110 : RA K B B := «lemma:ray4» K B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h111 : EA B K X A K M := «lemma:equalangleshelper» B K X A K X A M (by bk) h108 h85
  have h113 : EA A K M B K M := «lemma:equalangleshelper» A K M B K X B M (by bk) h110 h85
  have h115 : EE A M B M := («proposition:04» K A K B M M h10 (by bk) h113).1
  have h116 : EA K A M K B M := («proposition:04» K A K B M M h10 (by bk) h113).2.1
  have h117 : EA K M A K M B := («proposition:04» K A K B M M h10 (by bk) h113).2.2
  have h119 : RR K B M := «lemma:equaltorightisright» K A M K B M h84 (by bk)
  have h120 : NC K A M := «lemma:rightangleNC» K A M h84
  have h123 : NC K B M := «lemma:rightangleNC» K B M h119
  have h126 : EA A M K K M B := «lemma:equalanglestransitive» A M K K M A K M B (by bk) h117
  have h127 : EA A M K B M K := «lemma:equalanglestransitive» A M K K M B B M K h126 (by bk)
  exact ⟨M, X, (show (RR K A M) ∧ (RR K B M) ∧ (BE A X B) ∧ (BE K X M) ∧ (EA A M K B M K) ∧ (RR A X K) by bk)⟩

end Euclid
