import EuclidAuto.Basic
import EuclidAuto.L_PGflip
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TWcommutative» (A B C D a b c d P Q R S : 𝕄) (h1 : TW A B C D a b c d P Q R S) :
    TW a b c d A B C D P Q R S := by
  obtain ⟨K, L, M, N, H, G, h2⟩ := id h1
  have h11 : PG L K N M := «lemma:PGflip» K L M N (by bk)
  have h14 : PG L H G M := «lemma:PGflip» H L M G (by bk)
  have h15 : PG H K N G := «lemma:PGflip» K H G N (by bk)
  have h16 : EF a b c d H L M G := «axiom:EFsymmetric» H L M G a b c d (by bk)
  have h17 : EF a b c d L H G M := («axiom:EFpermutation» a b c d H L M G h16).2.2.2.1
  have h18 : EF L H G M a b c d := «axiom:EFsymmetric» a b c d L H G M h17
  have h19 : EF A B C D K H G N := «axiom:EFsymmetric» K H G N A B C D (by bk)
  have h20 : EF A B C D H K N G := («axiom:EFpermutation» A B C D K H G N h19).2.2.2.1
  have h21 : EF H K N G A B C D := «axiom:EFsymmetric» A B C D H K N G h20
  have h22 : EF P Q R S K L M N := «axiom:EFsymmetric» K L M N P Q R S (by bk)
  have h23 : EF P Q R S L K N M := («axiom:EFpermutation» P Q R S K L M N h22).2.2.2.1
  have h24 : EF L K N M P Q R S := «axiom:EFsymmetric» P Q R S L K N M h23
  have h25 : TW a b c d A B C D P Q R S := ⟨L, K, N, M, H, G, h11, (show BE L H K by bk), (show BE M G N by bk), h14, h15, h18, h21, h24⟩
  exact h25

end Euclid
