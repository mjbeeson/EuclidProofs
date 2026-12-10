import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_EFreflexive
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_PGrotate
import EuclidLean.L_PGstack
import EuclidLean.L_RTcongruence
import EuclidLean.L_RTsymmetric
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_diagonalsbisect
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_parallelNC
import EuclidLean.L_ray4
import EuclidLean.Prop13
import EuclidLean.Prop14
import EuclidLean.Prop45B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TWexists» (A B D C O a b d c o : 𝕄) (h1 : NC A B D) (h2 : NC C B D) (h3 : BE A O C) (h4 : BE B O D) (h5 : NC a b d) (h6 : NC c b d) (h7 : BE a o c) (h8 : BE b o d) :
    ∃ X Y Z U, TW A B C D a b c d X Y Z U := by
  obtain ⟨H, G, h9⟩ := «proposition:45B» A B D A B D C O A B D h1 h1 h2 h3 h4 h1
  have h10 : PG A B H G := h9.1
  have h11 : EF A B H G A B C D := h9.2.2.1
  have h12 : PR A B H G := h10.1
  have h13 : NC A B H := («lemma:parallelNC» A B H G h12).1
  have h14 : NC B H G := («lemma:parallelNC» A B H G h12).2.2.1
  have h15 : NE B H := («lemma:NCdistinct» B H G h14).1
  obtain ⟨E, h16⟩ := «lemma:extension» B H B H h15 h15
  have h17 : BE B H E := h16.1
  have h18 : NC H B G := («lemma:NCorder» B H G h14).1
  have h19 : H = H := «cn:equalityreflexive» H
  have h20 : CO H B H := Or.inr (Or.inl h19)
  have h21 : CO B H E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h17))))
  have h22 : CO H B E := («lemma:collinearorder» B H E h21).1
  have h23 : NE H E := («lemma:betweennotequal» B H E h17).1
  have h24 : NC H E G := «lemma:NChelper» H B G H E h18 h20 h22 h23
  have h25 : NC G H E := («lemma:NCorder» H E G h24).2.2.1
  have h26 : NC G H B := («lemma:NCorder» H B G h18).2.2.1
  obtain ⟨L, M, h27⟩ := «proposition:45B» G H E a b d c o G H B h25 h5 h6 h7 h8 h26
  have h28 : PG G H L M := h27.1
  have h29 : EA G H L G H E := h27.2.1
  have h30 : EF G H L M a b c d := h27.2.2.1
  have h31 : OS L G H B := h27.2.2.2
  have h32 : NC G H B := h26
  have h33 : RT E H G G H B := «proposition:13» B H E G h17 h25
  have h34 : RT G H B E H G := «lemma:RTsymmetric» E H G G H B h33
  have h35 : EA G H B B H G := «lemma:ABCequalsCBA» G H B h32
  have h36 : RT B H G E H G := «lemma:RTcongruence» G H B E H G B H G h34 h35
  have h37 : RT E H G B H G := «lemma:RTsymmetric» B H G E H G h36
  have h38 : EA G H E G H L := «lemma:equalanglessymmetric» G H L G H E h29
  have h39 : NC E H G := («lemma:NCorder» H E G h24).1
  have h40 : EA E H G G H E := «lemma:ABCequalsCBA» E H G h39
  have h41 : EA E H G G H L := «lemma:equalanglestransitive» E H G G H E G H L h40 h38
  have h42 : RT G H L B H G := «lemma:RTcongruence» E H G B H G G H L h37 h41
  have h43 : RT B H G G H L := «lemma:RTsymmetric» G H L B H G h42
  have h44 : NE H G := («lemma:NCdistinct» E H G h39).2.1
  have h45 : G = G := «cn:equalityreflexive» G
  have h46 : (BE H G G) ∨ (G = G) ∨ (BE H G G) := Or.inr (Or.inl h45)
  have h47 : RA H G G := «lemma:ray4» H G G (Or.inr (Or.inl h45)) h44
  have h48 : (SU B H G G L) ∧ (BE B H L) := «proposition:14» B H G G L h43 h47 h31
  have h49 : BE B H L := h48.2
  have h50 : (PG A B L M) ∧ (BE A G M) := «lemma:PGstack» A B H G L M h10 h28 h49
  have h51 : PG A B L M := h50.1
  have h52 : BE A G M := h50.2
  have h53 : PG B L M A := «lemma:PGrotate» A B L M h51
  have h54 : PG B H G A := «lemma:PGrotate» A B H G h10
  have h55 : PG H L M G := «lemma:PGrotate» G H L M h28
  have h56 : EF A B C D A B H G := «axiom:EFsymmetric» A B H G A B C D h11
  have h57 : EF A B C D B H G A := («axiom:EFpermutation» A B C D A B H G h56).1
  have h58 : EF B H G A A B C D := «axiom:EFsymmetric» A B C D B H G A h57
  have h59 : EF a b c d G H L M := «axiom:EFsymmetric» G H L M a b c d h30
  have h60 : EF a b c d H L M G := («axiom:EFpermutation» a b c d G H L M h59).1
  have h61 : EF H L M G a b c d := «axiom:EFsymmetric» a b c d H L M G h60
  obtain ⟨p, h62⟩ := «lemma:diagonalsbisect» B L M A h53
  have h63 : MI B p M := h62.1
  have h64 : MI L p A := h62.2
  have h65 : (BE B p M) ∧ (EE B p p M) := h63
  have h66 : BE B p M := h65.1
  have h67 : (BE L p A) ∧ (EE L p p A) := h64
  have h68 : BE L p A := h67.1
  have h69 : PR B L M A := h53.1
  have h70 : NC B L M := («lemma:parallelNC» B L M A h69).1
  have h71 : EF B L M A B L M A := «lemma:EFreflexive» B p M L A h66 h68 h70
  have h72 : TW A B C D a b c d B L M A := ⟨B, L, M, A, H, G, h53, h49, h52, h54, h55, h58, h61, h71⟩
  exact ⟨B, L, M, A, h72⟩

end Euclid
