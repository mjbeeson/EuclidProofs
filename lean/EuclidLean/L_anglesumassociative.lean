import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_6b
import EuclidLean.L_angleaddition
import EuclidLean.L_angleaddition2
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesumassociative» (A B C D E F P Q R T U V S Y Z G H J : 𝕄) (h1 : AS A B C D E F P Q R) (h2 : AS P Q R T U V S Y Z) (h3 : AS D E F T U V G H J) :
    AS A B C G H J S Y Z := by
  obtain ⟨X, h4⟩ := id h1
  have h5 : EA A B C P Q X := h4.1
  have h6 : EA D E F X Q R := h4.2.1
  have h7 : BE P X R := h4.2.2
  obtain ⟨W, h8⟩ := id h2
  have h9 : EA P Q R S Y W := h8.1
  have h10 : EA T U V W Y Z := h8.2.1
  have h11 : BE S W Z := h8.2.2
  obtain ⟨K, h12⟩ := id h3
  have h13 : EA D E F G H K := h12.1
  have h14 : EA T U V K H J := h12.2.1
  have h15 : BE G K J := h12.2.2
  have h16 : AS A B C D E F P Q R := h1
  have h17 : EA P Q R S Y W := h8.1
  have h18 : AS A B C D E F S Y W := «lemma:angleaddition2» A B C D E F P Q R S Y W h16 h17
  obtain ⟨L, h19⟩ := id h18
  have h20 : EA A B C S Y L := h19.1
  have h21 : EA D E F L Y W := h19.2.1
  have h22 : BE S L W := h19.2.2
  have h23 : BE S W Z := h8.2.2
  have h24 : BE S L Z := «lemma:3.6b» S L W Z h22 h23
  have h25 : BE L W Z := «lemma:3.6a» S L W Z h22 h23
  have h26 : EA D E F L Y W := h19.2.1
  have h27 : EA T U V W Y Z := h8.2.1
  have h28 : AS D E F T U V L Y Z := ⟨W, h26, h27, h25⟩
  have h29 : AS D E F T U V G H J := h3
  have h30 : EA X Q R D E F := «lemma:equalanglessymmetric» D E F X Q R h6
  have h31 : EA K H J T U V := «lemma:equalanglessymmetric» T U V K H J h14
  have h32 : NC D E F := «lemma:equalanglesNC» X Q R D E F h30
  have h33 : NC T U V := «lemma:equalanglesNC» K H J T U V h31
  have h34 : EA D E F D E F := «lemma:equalanglesreflexive» D E F h32
  have h35 : EA T U V T U V := «lemma:equalanglesreflexive» T U V h33
  have h36 : EA G H J L Y Z := «lemma:angleaddition» D E F T U V G H J D E F T U V L Y Z h29 h34 h35 h28
  have h37 : EA A B C S Y L := h19.1
  have h38 : AS A B C G H J S Y Z := ⟨L, h37, h36, h24⟩
  exact h38

end Euclid
