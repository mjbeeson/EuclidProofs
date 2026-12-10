import EuclidAuto.Basic
import EuclidAuto.L_EFreflexive
import EuclidAuto.L_NChelper
import EuclidAuto.L_PGrotate
import EuclidAuto.L_PGstack
import EuclidAuto.L_RTcongruence
import EuclidAuto.L_RTsymmetric
import EuclidAuto.L_diagonalsbisect
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_parallelNC
import EuclidAuto.L_ray4
import EuclidAuto.Prop13
import EuclidAuto.Prop14
import EuclidAuto.Prop45B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TWexists» (A B D C O a b d c o : 𝕄) (h1 : NC A B D) (h2 : NC C B D) (h3 : BE A O C) (h4 : BE B O D) (h5 : NC a b d) (h6 : NC c b d) (h7 : BE a o c) (h8 : BE b o d) :
    ∃ X Y Z U, TW A B C D a b c d X Y Z U := by
  obtain ⟨H, G, h9⟩ := «proposition:45B» A B D A B D C O A B D h1 h1 h2 h3 h4 h1
  have h12 : PR A B H G := (show PG A B H G by bk).1
  have h13 : NC A B H := («lemma:parallelNC» A B H G h12).1
  have h14 : NC B H G := («lemma:parallelNC» A B H G h12).2.2.1
  obtain ⟨E, h16⟩ := «lemma:extension» B H B H (by bk) (by bk)
  have h20 : CO H B H := Or.inr (Or.inl (show H = H by bk))
  have h21 : CO B H E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B H E by bk)))))
  have h24 : NC H E G := «lemma:NChelper» H B G H E (by bk) h20 (by bk) (by bk)
  obtain ⟨L, M, h27⟩ := «proposition:45B» G H E a b d c o G H B (by bk) h5 h6 h7 h8 (by bk)
  have h33 : RT E H G G H B := «proposition:13» B H E G (by bk) (by bk)
  have h34 : RT G H B E H G := «lemma:RTsymmetric» E H G G H B h33
  have h36 : RT B H G E H G := «lemma:RTcongruence» G H B E H G B H G h34 (by bk)
  have h37 : RT E H G B H G := «lemma:RTsymmetric» B H G E H G h36
  have h41 : EA E H G G H L := «lemma:equalanglestransitive» E H G G H E G H L (by bk) (by bk)
  have h42 : RT G H L B H G := «lemma:RTcongruence» E H G B H G G H L h37 h41
  have h43 : RT B H G G H L := «lemma:RTsymmetric» G H L B H G h42
  have h47 : RA H G G := «lemma:ray4» H G G (Or.inr (Or.inl (show G = G by bk))) (by bk)
  have h48 : (SU B H G G L) ∧ (BE B H L) := «proposition:14» B H G G L h43 h47 (by bk)
  have h50 : (PG A B L M) ∧ (BE A G M) := «lemma:PGstack» A B H G L M (by bk) (by bk) (by bk)
  have h53 : PG B L M A := «lemma:PGrotate» A B L M (by bk)
  have h54 : PG B H G A := «lemma:PGrotate» A B H G (by bk)
  have h55 : PG H L M G := «lemma:PGrotate» G H L M (by bk)
  have h56 : EF A B C D A B H G := «axiom:EFsymmetric» A B H G A B C D (by bk)
  have h57 : EF A B C D B H G A := («axiom:EFpermutation» A B C D A B H G h56).1
  have h58 : EF B H G A A B C D := «axiom:EFsymmetric» A B C D B H G A h57
  have h59 : EF a b c d G H L M := «axiom:EFsymmetric» G H L M a b c d (by bk)
  have h60 : EF a b c d H L M G := («axiom:EFpermutation» a b c d G H L M h59).1
  have h61 : EF H L M G a b c d := «axiom:EFsymmetric» a b c d H L M G h60
  obtain ⟨p, h62⟩ := «lemma:diagonalsbisect» B L M A h53
  have h65 : (BE B p M) ∧ (EE B p p M) := (show MI B p M by bk)
  have h67 : (BE L p A) ∧ (EE L p p A) := (show MI L p A by bk)
  have h69 : PR B L M A := h53.1
  have h70 : NC B L M := («lemma:parallelNC» B L M A h69).1
  have h71 : EF B L M A B L M A := «lemma:EFreflexive» B p M L A (by bk) (by bk) h70
  have h72 : TW A B C D a b c d B L M A := ⟨B, L, M, A, H, G, h53, (show BE B H L by bk), (show BE A G M by bk), h54, h55, h58, h61, h71⟩
  exact ⟨B, L, M, A, h72⟩

end Euclid
