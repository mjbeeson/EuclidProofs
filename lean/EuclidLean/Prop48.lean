import EuclidLean.Basic
import EuclidLean.L_8_3
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_PGrectangle
import EuclidLean.L_PGrotate
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equaltorightisright
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_oppositesideflip
import EuclidLean.L_paste5
import EuclidLean.L_rectanglerotate
import EuclidLean.L_rightangleNC
import EuclidLean.L_squaresequal
import EuclidLean.Prop08
import EuclidLean.Prop11B
import EuclidLean.Prop46
import EuclidLean.Prop47
import EuclidLean.Prop48A

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:48» (A B C F G K H E D M L : 𝕄) (h1 : TR A B C) (h2 : SQ A B F G) (h3 : SQ A C K H) (h4 : SQ B C E D) (h5 : BE B M C) (h6 : BE E L D) (h7 : EF A B F G B M L D) (h8 : EF A C K H M C E L) (h9 : RE M C E L) :
    RR B A C := by
  have h10 : NC A B C := h1
  have h11 : NE A C := («lemma:NCdistinct» A B C h10).2.2.1
  have h12 : NE A B := («lemma:NCdistinct» A B C h10).1
  have h13 : NE B A := «lemma:inequalitysymmetric» A B h12
  obtain ⟨R, h14⟩ := «lemma:extension» B A A B h13 h12
  have h15 : BE B A R := h14.1
  have h16 : CO B A R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
  have h17 : CO A B R := («lemma:collinearorder» B A R h16).1
  have h18 : B = B := «cn:equalityreflexive» B
  have h19 : CO A B B := Or.inr (Or.inr (Or.inl h18))
  have h20 : NE B R := («lemma:betweennotequal» B A R h15).2.2
  have h21 : NE R B := «lemma:inequalitysymmetric» B R h20
  have h22 : NC R B C := «lemma:NChelper» A B C R B h10 h17 h19 h21
  have h23 : NC B R C := («lemma:NCorder» R B C h22).1
  obtain ⟨Q, h24⟩ := «proposition:11B» B A R C h15 h23
  have h25 : RR B A Q := h24.1
  have h26 : NC B A Q := «lemma:rightangleNC» B A Q h25
  have h27 : NE A Q := («lemma:NCdistinct» B A Q h26).2.1
  obtain ⟨c, h28⟩ := «lemma:layoff» A Q A C h27 h11
  have h29 : RA A Q c := h28.1
  have h30 : EE A c A C := h28.2
  have h31 : RR B A c := «lemma:8.3» B A Q c h25 h29
  have h32 : NC B A c := «lemma:rightangleNC» B A c h31
  have h33 : NC A B c := («lemma:NCorder» B A c h32).1
  obtain ⟨f, g, h34⟩ := «proposition:46» A B c h12 h33
  have h35 : SQ A B f g := h34.1
  have h36 : OS g A B c := h34.2.1
  have h37 : NE A c := («lemma:NCdistinct» B A c h32).2.1
  have h38 : NC A c B := («lemma:NCorder» B A c h32).2.1
  obtain ⟨k, h, h39⟩ := «proposition:46» A c B h37 h38
  have h40 : SQ A c k h := h39.1
  have h41 : OS h A c B := h39.2.1
  have h42 : NE B c := («lemma:NCdistinct» A B c h33).2.1
  have h43 : NC B c A := («lemma:NCorder» A B c h33).2.1
  obtain ⟨e, d, h44⟩ := «proposition:46» B c A h42 h43
  have h45 : SQ B c e d := h44.1
  have h46 : OS d B c A := h44.2.1
  have h47 : TR A B c := h33
  have h48 : OS g B A c := «lemma:oppositesideflip» g A B c h36
  have h49 : OS h c A B := «lemma:oppositesideflip» h A c B h41
  have h50 : OS d c B A := «lemma:oppositesideflip» d B c A h46
  obtain ⟨m, l, h51⟩ := «proposition:47» A B c f g k h e d h47 h31 h35 h48 h40 h49 h45 h50
  have h52 : BE B m c := h51.2.1
  have h53 : PG m c e l := h51.2.2.1
  have h54 : BE d l e := h51.2.2.2.1
  have h55 : EF A B f g B m l d := h51.2.2.2.2.1
  have h56 : EF A c k h m c e l := h51.2.2.2.2.2
  have h57 : EE A C A c := «lemma:congruencesymmetric» A c A C h30
  have h58 : EF A C K H A c k h := «lemma:squaresequal» A C A c K H k h h57 h3 h40
  have h59 : EE A B A B := «cn:congruencereflexive» A B
  have h60 : EF A B F G A B f g := «lemma:squaresequal» A B A B F G f g h59 h2 h35
  have h61 : EF A B F G B m l d := «axiom:EFtransitive» A B F G A B f g B m l d h60 h55
  have h62 : EF B M L D A B F G := «axiom:EFsymmetric» A B F G B M L D h7
  have h63 : EF B M L D B m l d := «axiom:EFtransitive» B M L D A B F G B m l d h62 h61
  have h64 : EF M C E L A C K H := «axiom:EFsymmetric» A C K H M C E L h8
  have h65 : EF M C E L A c k h := «axiom:EFtransitive» M C E L A C K H A c k h h64 h58
  have h66 : EF M C E L m c e l := «axiom:EFtransitive» M C E L A c k h m c e l h65 h56
  have h67 : BE e l d := «axiom:betweennesssymmetry» d l e h54
  have h68 : RR B c e := h45.2.2.2.2.1
  have h69 : NE m c := («lemma:betweennotequal» B m c h52).1
  have h70 : CO B m c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h52))))
  have h71 : CO B c m := («lemma:collinearorder» B m c h70).2.2.2.1
  have h72 : RR m c e := «lemma:collinearright» B c e m h68 h71 h69
  have h73 : PG c e l m := «lemma:PGrotate» m c e l h53
  have h74 : RE c e l m := «lemma:PGrectangle» c e l m h73 h72
  have h75 : RE e l m c := «lemma:rectanglerotate» c e l m h74
  have h76 : RE l m c e := «lemma:rectanglerotate» e l m c h75
  have h77 : RE m c e l := «lemma:rectanglerotate» l m c e h76
  have h78 : EF B C E D B c e d := «lemma:paste5» B M L D B m l d C E c e h63 h66 h5 h52 h6 h67 h9 h77
  have h79 : EE B C B c := «proposition:48A» B C E D B c e d h4 h45 h78
  have h80 : EE A C A c := «lemma:congruencesymmetric» A c A C h30
  have h81 : TR A B c := h33
  have h82 : EA B A C B A c := («proposition:08» A B C A B c h1 h81 h59 h80 h79).1
  have h83 : RR B A C := «lemma:equaltorightisright» B A c B A C h31 h82
  exact h83

end Euclid
