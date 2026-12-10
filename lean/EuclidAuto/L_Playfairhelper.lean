import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_layoff
import EuclidAuto.L_parallelNC
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_samesidetransitive
import EuclidAuto.Prop04
import EuclidAuto.Prop07
import EuclidAuto.Prop29B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:Playfairhelper» (A B C D E : 𝕄) (h1 : PR A B C D) (h2 : PR A B C E) (h3 : CR A D B C) (h4 : CR A E B C) :
    CO C D E := by
  obtain ⟨M, h5⟩ := id h3
  obtain ⟨m, h6⟩ := id h4
  have h14 : CO B M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B M C by bk)))))
  have h15 : CO B m C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B m C by bk)))))
  have h18 : NC B C E := («lemma:parallelNC» A B C E h2).2.2.1
  have h20 : NC B C D := («lemma:parallelNC» A B C D h1).2.2.1
  have h22 : OS E C B A := ⟨m, (show BE E m A by bk), (show CO C B m by bk), (show NC C B E by bk)⟩
  have h23 : OS D C B A := ⟨M, (show BE D M A by bk), (show CO C B M by bk), (show NC C B D by bk)⟩
  have h28 : EA E C B C B A := «proposition:29B» E C B A (by bk) h22
  have h29 : EA D C B C B A := «proposition:29B» D C B A (by bk) h23
  have h31 : EA E C B D C B := «lemma:equalanglestransitive» E C B C B A D C B h28 (by bk)
  obtain ⟨e, h34⟩ := «lemma:layoff» C E C D (by bk) (by bk)
  have h39 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h43 : EA E C B e C B := «lemma:equalangleshelper» E C B E C B e B (by bk) (by bk) h39
  have h45 : EA e C B D C B := «lemma:equalanglestransitive» e C B E C B D C B (by bk) h31
  have h46 : CO C E e := «lemma:rayimpliescollinear» C E e (by bk)
  have h48 : CO C E C := Or.inr (Or.inl (show C = C by bk))
  have h50 : NE C e := «lemma:raystrict» C E e (by bk)
  have h51 : NC C e B := «lemma:NChelper» C E B C e (by bk) h48 h46 h50
  have h53 : EE e B D B := («proposition:04» C e C D B B (by bk) (by bk) h45).1
  have h54 : NC B C E := («lemma:parallelNC» A B C E h2).2.2.1
  have h56 : NC B C D := («lemma:parallelNC» A B C D h1).2.2.1
  have h59 : SS E D C B := ⟨A, m, M, (show CO C B m by bk), (show CO C B M by bk), (show BE E m A by bk), (show BE D M A by bk), (show NC C B E by bk), (show NC C B D by bk)⟩
  have h61 : CO C C B := Or.inl (show C = C by bk)
  have h62 : RA C e E := «lemma:ray5» C E e (by bk)
  have h63 : SS e e C B := «lemma:samesidereflexive» C B e (by bk)
  have h64 : SS e E C B := «lemma:sameside2» e e C B C E h63 h61 h62
  have h65 : SS e D C B := «lemma:samesidetransitive» e E C B D h64 h59
  have h68 : e = D := «proposition:07» C B e D (by bk) (by bk) (by bk) h65
  have h69 : CO C E D := by subst h68; exact h46
  exact (show CO C D E by bk)

end Euclid
