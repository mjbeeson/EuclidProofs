import EuclidLean.Basic
import EuclidLean.L_PGflip

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TWcommutative» (A B C D a b c d P Q R S : 𝕄) (h1 : TW A B C D a b c d P Q R S) :
    TW a b c d A B C D P Q R S := by
  obtain ⟨K, L, M, N, H, G, h2⟩ := id h1
  have h3 : PG K L M N := h2.1
  have h4 : BE K H L := h2.2.1
  have h5 : BE N G M := h2.2.2.1
  have h6 : PG K H G N := h2.2.2.2.1
  have h7 : PG H L M G := h2.2.2.2.2.1
  have h8 : EF K H G N A B C D := h2.2.2.2.2.2.1
  have h9 : EF H L M G a b c d := h2.2.2.2.2.2.2.1
  have h10 : EF K L M N P Q R S := h2.2.2.2.2.2.2.2
  have h11 : PG L K N M := «lemma:PGflip» K L M N h3
  have h12 : BE L H K := «axiom:betweennesssymmetry» K H L h4
  have h13 : BE M G N := «axiom:betweennesssymmetry» N G M h5
  have h14 : PG L H G M := «lemma:PGflip» H L M G h7
  have h15 : PG H K N G := «lemma:PGflip» K H G N h6
  have h16 : EF a b c d H L M G := «axiom:EFsymmetric» H L M G a b c d h9
  have h17 : EF a b c d L H G M := («axiom:EFpermutation» a b c d H L M G h16).2.2.2.1
  have h18 : EF L H G M a b c d := «axiom:EFsymmetric» a b c d L H G M h17
  have h19 : EF A B C D K H G N := «axiom:EFsymmetric» K H G N A B C D h8
  have h20 : EF A B C D H K N G := («axiom:EFpermutation» A B C D K H G N h19).2.2.2.1
  have h21 : EF H K N G A B C D := «axiom:EFsymmetric» A B C D H K N G h20
  have h22 : EF P Q R S K L M N := «axiom:EFsymmetric» K L M N P Q R S h10
  have h23 : EF P Q R S L K N M := («axiom:EFpermutation» P Q R S K L M N h22).2.2.2.1
  have h24 : EF L K N M P Q R S := «axiom:EFsymmetric» P Q R S L K N M h23
  have h25 : TW a b c d A B C D P Q R S := ⟨L, K, N, M, H, G, h11, h12, h13, h14, h15, h18, h21, h24⟩
  exact h25

end Euclid
