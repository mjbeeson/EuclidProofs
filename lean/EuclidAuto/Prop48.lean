import EuclidAuto.Basic
import EuclidAuto.L_8_3
import EuclidAuto.L_NChelper
import EuclidAuto.L_PGrectangle
import EuclidAuto.L_PGrotate
import EuclidAuto.L_collinearright
import EuclidAuto.L_equaltorightisright
import EuclidAuto.L_extension
import EuclidAuto.L_layoff
import EuclidAuto.L_oppositesideflip
import EuclidAuto.L_paste5
import EuclidAuto.L_rectanglerotate
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_squaresequal
import EuclidAuto.Prop08
import EuclidAuto.Prop11B
import EuclidAuto.Prop46
import EuclidAuto.Prop47
import EuclidAuto.Prop48A
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:48» (A B C F G K H E D M L : 𝕄) (h1 : TR A B C) (h2 : SQ A B F G) (h3 : SQ A C K H) (h4 : SQ B C E D) (h5 : BE B M C) (h6 : BE E L D) (h7 : EF A B F G B M L D) (h8 : EF A C K H M C E L) (h9 : RE M C E L) :
    RR B A C := by
  have h10 : NC A B C := h1
  obtain ⟨R, h14⟩ := «lemma:extension» B A A B (by bk) (by bk)
  have h16 : CO B A R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B A R by bk)))))
  have h19 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h22 : NC R B C := «lemma:NChelper» A B C R B h10 (by bk) h19 (by bk)
  obtain ⟨Q, h24⟩ := «proposition:11B» B A R C (by bk) (by bk)
  have h26 : NC B A Q := «lemma:rightangleNC» B A Q (by bk)
  obtain ⟨c, h28⟩ := «lemma:layoff» A Q A C (by bk) (by bk)
  have h31 : RR B A c := «lemma:8.3» B A Q c (by bk) (by bk)
  have h32 : NC B A c := «lemma:rightangleNC» B A c h31
  obtain ⟨f, g, h34⟩ := «proposition:46» A B c (by bk) (by bk)
  obtain ⟨k, h, h39⟩ := «proposition:46» A c B (by bk) (by bk)
  obtain ⟨e, d, h44⟩ := «proposition:46» B c A (by bk) (by bk)
  have h47 : TR A B c := (show NC A B c by bk)
  have h48 : OS g B A c := «lemma:oppositesideflip» g A B c (by bk)
  have h49 : OS h c A B := «lemma:oppositesideflip» h A c B (by bk)
  have h50 : OS d c B A := «lemma:oppositesideflip» d B c A (by bk)
  obtain ⟨m, l, h51⟩ := «proposition:47» A B c f g k h e d h47 h31 (by bk) h48 (by bk) h49 (by bk) h50
  have h58 : EF A C K H A c k h := «lemma:squaresequal» A C A c K H k h (by bk) h3 (by bk)
  have h60 : EF A B F G A B f g := «lemma:squaresequal» A B A B F G f g (by bk) h2 (by bk)
  have h61 : EF A B F G B m l d := «axiom:EFtransitive» A B F G A B f g B m l d h60 (by bk)
  have h62 : EF B M L D A B F G := «axiom:EFsymmetric» A B F G B M L D h7
  have h63 : EF B M L D B m l d := «axiom:EFtransitive» B M L D A B F G B m l d h62 h61
  have h64 : EF M C E L A C K H := «axiom:EFsymmetric» A C K H M C E L h8
  have h65 : EF M C E L A c k h := «axiom:EFtransitive» M C E L A C K H A c k h h64 h58
  have h66 : EF M C E L m c e l := «axiom:EFtransitive» M C E L A c k h m c e l h65 (by bk)
  have h68 : RR B c e := (show SQ B c e d by bk).2.2.2.2.1
  have h70 : CO B m c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B m c by bk)))))
  have h72 : RR m c e := «lemma:collinearright» B c e m h68 (by bk) (by bk)
  have h73 : PG c e l m := «lemma:PGrotate» m c e l (by bk)
  have h74 : RE c e l m := «lemma:PGrectangle» c e l m h73 h72
  have h75 : RE e l m c := «lemma:rectanglerotate» c e l m h74
  have h76 : RE l m c e := «lemma:rectanglerotate» e l m c h75
  have h77 : RE m c e l := «lemma:rectanglerotate» l m c e h76
  have h78 : EF B C E D B c e d := «lemma:paste5» B M L D B m l d C E c e h63 h66 h5 (by bk) h6 (by bk) h9 h77
  have h79 : EE B C B c := «proposition:48A» B C E D B c e d h4 (by bk) h78
  have h81 : TR A B c := (show NC A B c by bk)
  have h82 : EA B A C B A c := («proposition:08» A B C A B c h1 h81 (by bk) (by bk) h79).1
  have h83 : RR B A C := «lemma:equaltorightisright» B A c B A C h31 h82
  exact h83

end Euclid
