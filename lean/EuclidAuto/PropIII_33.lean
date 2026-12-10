import EuclidAuto.Basic
import EuclidAuto.L_EuclidOriginal
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleaddition
import EuclidAuto.L_anglesumcommutative
import EuclidAuto.L_anglesumrespectscongruence
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_samesideflip
import EuclidAuto.L_samesidetransitive
import EuclidAuto.L_supplements
import EuclidAuto.Prop10
import EuclidAuto.Prop11
import EuclidAuto.Prop23C
import EuclidAuto.Prop32
import EuclidAuto.PropIV_5
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.33» (A B K L N : 𝕄) (h1 : NE A B) (h2 : NC K L N) :
    ∃ J X Y, (CI J X X A) ∧ (ON B J) ∧ (ON Y J) ∧ (EA A Y B K L N) := by
  obtain ⟨l, h5⟩ := «lemma:extension» K L K L (by bk) (by bk)
  have h8 : TR N K L := (show NC N K L by bk)
  have h9 : AS L N K N K L N L l := «proposition:32» N K L l h8 (by bk)
  have h10 : AS N K L L N K N L l := («lemma:anglesumcommutative» L N K N K L N L l h9).2
  obtain ⟨F, h11⟩ := «proposition:10» A B h1
  obtain ⟨h, h13⟩ := «proposition:11» A F B (by bk)
  have h14 : NC A F h := «lemma:rightangleNC» A F h h13
  have h15 : CO A F B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A F B by bk)))))
  have h17 : CO A F A := Or.inr (Or.inl (show A = A by bk))
  have h19 : NC A B h := «lemma:NChelper» A F h A B h14 h17 h15 h1
  obtain ⟨a, y, h22⟩ := «proposition:23C» A B N K L h h1 (by bk) h19
  obtain ⟨b, z, h30⟩ := «proposition:23C» B A L N K h (by bk) (by bk) (by bk)
  have h35 : NC a A y := «lemma:equalanglesNC» N K L a A y (by bk)
  have h39 : RA A a a := «lemma:ray4» A a a (Or.inr (Or.inl (show a = a by bk))) (by bk)
  have h40 : RA A y B := «lemma:ray5» A B y (by bk)
  have h41 : EA N K L a A B := «lemma:equalangleshelper» N K L a A y a B (by bk) h39 h40
  have h44 : NC b B z := «lemma:equalanglesNC» L N K b B z (by bk)
  have h48 : RA B b b := «lemma:ray4» B b b (Or.inr (Or.inl (show b = b by bk))) (by bk)
  have h49 : RA B z A := «lemma:ray5» B A z (by bk)
  have h50 : EA L N K b B A := «lemma:equalangleshelper» L N K b B z b A (by bk) h48 h49
  have h51 : SS b h A B := «lemma:samesideflip» b h B A (by bk)
  have h53 : SS a b A B := «lemma:samesidetransitive» a h A B b (by bk) (by bk)
  obtain ⟨u, r, s, h55⟩ := id h53
  obtain ⟨p, h59⟩ := «lemma:extension» a A a A (by bk) (by bk)
  have h61 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h62 : OS a A B p := ⟨A, (show BE a A p by bk), h61, (show NC A B a by bk)⟩
  have h63 : OS b A B p := «lemma:planeseparation» b a A B p (by bk) h62
  have h64 : OS p A B b := «lemma:oppositesidesymmetric» b A B p h63
  obtain ⟨q, h67⟩ := «lemma:extension» b B b B (by bk) (by bk)
  have h73 : EA A B b L N K := «lemma:equalanglestransitive» A B b b B A L N K (by bk) (by bk)
  have h76 : AS a A B A B b N L l := «lemma:anglesumrespectscongruence» N K L L N K N L l a A B A B b h10 (by bk) (by bk)
  obtain ⟨Y, h77⟩ := «lemma:EuclidOriginal» p A a q B b N L l (by bk) (by bk) h64 h76
  obtain ⟨g, h80⟩ := id h64
  have h82 : OS p A B Y := ⟨A, (show BE p A Y by bk), h61, (show NC A B p by bk)⟩
  have h83 : OS Y A B p := «lemma:oppositesidesymmetric» p A B Y h82
  obtain ⟨e, h84⟩ := id h83
  have h86 : RA A a Y := ⟨p, (show BE p A Y by bk), (show BE p A a by bk)⟩
  have h87 : RA B b Y := ⟨q, (show BE q B Y by bk), (show BE q B b by bk)⟩
  have h92 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) h1
  have h93 : EA a A B Y A B := «lemma:equalangleshelper» a A B a A B Y B (by bk) h86 h92
  have h96 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h97 : EA A B b A B Y := «lemma:equalangleshelper» A B b A B b A Y (by bk) h96 h87
  obtain ⟨w, h101⟩ := «lemma:extension» A Y A Y (by bk) (by bk)
  have h104 : TR B A Y := (show NC B A Y by bk)
  have h105 : AS Y B A B A Y B Y w := «proposition:32» B A Y w h104 (by bk)
  have h107 : EA L N K A B Y := «lemma:equalanglestransitive» L N K A B b A B Y (by bk) h97
  have h108 : EA L N K Y B A := «lemma:equalanglestransitive» L N K A B Y Y B A h107 (by bk)
  have h110 : EA N K L Y A B := «lemma:equalanglestransitive» N K L a A B Y A B (by bk) h93
  have h111 : EA N K L B A Y := «lemma:equalanglestransitive» N K L Y A B B A Y h110 (by bk)
  have h112 : EA N L l B Y w := «lemma:angleaddition» L N K N K L N L l Y B A B A Y B Y w h9 h108 h111 h105
  have h113 : CO A Y w := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A Y w by bk)))))
  have h116 : CO Y A Y := Or.inr (Or.inl (show Y = Y by bk))
  have h119 : NC w Y B := «lemma:NChelper» Y A B w Y (by bk) (by bk) h116 (by bk)
  have h122 : CO K L l := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K L l by bk)))))
  have h125 : CO L K L := Or.inr (Or.inl (show L = L by bk))
  have h128 : NC l L N := «lemma:NChelper» L K N l L (by bk) (by bk) h125 (by bk)
  have h131 : EA w Y B N L l := «lemma:equalanglestransitive» w Y B B Y w N L l (by bk) (by bk)
  have h132 : EA w Y B l L N := «lemma:equalanglestransitive» w Y B N L l l L N h131 (by bk)
  have h135 : RA Y B B := «lemma:ray4» Y B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h137 : SU w Y B B A := ⟨h135, (show BE w Y A by bk)⟩
  have h141 : RA L N N := «lemma:ray4» L N N (Or.inr (Or.inl (show N = N by bk))) (by bk)
  have h143 : SU l L N N K := ⟨h141, (show BE l L K by bk)⟩
  have h144 : EA B Y A N L K := «lemma:supplements» w Y B l L N B A N K h132 h137 h143
  have h146 : EA A Y B N L K := «lemma:equalanglestransitive» A Y B B Y A N L K (by bk) h144
  have h149 : EA A Y B K L N := «lemma:equalanglestransitive» A Y B N L K K L N h146 (by bk)
  obtain ⟨X, J, h150⟩ := «proposition:IV.5» A Y B (by bk)
  exact ⟨J, X, Y, (show (CI J X X A) ∧ (ON B J) ∧ (ON Y J) ∧ (EA A Y B K L N) by bk)⟩

end Euclid
