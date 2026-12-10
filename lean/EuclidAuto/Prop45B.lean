import EuclidAuto.Basic
import EuclidAuto.L_9_5
import EuclidAuto.L_Playfair
import EuclidAuto.L_RTcongruence
import EuclidAuto.L_RTsymmetric
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_diagonalsmeet
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_parallelNC
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.Prop14
import EuclidAuto.Prop29C
import EuclidAuto.Prop30
import EuclidAuto.Prop44
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:45B» (J E N A B D C O F K R : 𝕄) (h1 : NC J E N) (h2 : NC A B D) (h3 : NC C B D) (h4 : BE A O C) (h5 : BE B O D) (h6 : NC F K R) :
    ∃ X Y, (PG F K X Y) ∧ (EA F K X J E N) ∧ (EF F K X Y A B C D) ∧ (OS X F K R) := by
  have h7 : TR A B D := h2
  obtain ⟨H, G, m, h8⟩ := «proposition:44» A B D J E N F K R h7 h1 h6
  have h14 : (BE B m D) ∧ (EE B m m D) := (show MI B m D by bk)
  have h16 : PR F K H G := (show PG F K H G by bk).1
  have h17 : NC F K H := («lemma:parallelNC» F K H G h16).1
  have h20 : EA H K F J E N := «lemma:equalanglestransitive» H K F F K H J E N (by bk) (by bk)
  have h24 : TR D B C := (show NC D B C by bk)
  have h25 : PR F K H G := (show PG F K H G by bk).1
  have h26 : NC K H G := («lemma:parallelNC» F K H G h25).2.2.1
  obtain ⟨M, L, e, h29⟩ := «proposition:44» D B C J E N G H K h24 h1 (by bk)
  have h32 : BE B e C := (show MI B e C by bk).1
  have h37 : EA H K F G H M := «lemma:equalanglestransitive» H K F J E N G H M (by bk) (by bk)
  have h38 : PR F K H G := (show PG F K H G by bk).1
  obtain ⟨s, h41⟩ := «lemma:extension» H K H K (by bk) (by bk)
  have h44 : PR F G K H := (show PG F K H G by bk).2
  have h46 : TP K H F G := «lemma:paralleldef2B» K H F G (by bk)
  have h47 : SS F G K H := h46.2.2.2
  have h48 : RT F K H K H G := («proposition:29C» K F H G s (by bk) h47 (by bk)).2
  have h50 : NC H K F := «lemma:equalanglesNC» G H M H K F (by bk)
  have h53 : EA F K H G H M := «lemma:equalanglestransitive» F K H H K F G H M (by bk) h37
  have h54 : RT G H M K H G := «lemma:RTcongruence» F K H K H G G H M h48 h53
  have h55 : RT K H G G H M := «lemma:RTsymmetric» G H M K H G h54
  have h62 : RA H G G := «lemma:ray4» H G G (Or.inr (Or.inl (show G = G by bk))) (by bk)
  have h64 : BE K H M := («proposition:14» K H G G M (by bk) h62 (by bk)).2
  have h69 : NC G H M := «lemma:equalanglesNC» F K H G H M h53
  have h71 : PR G H M L := (show PG G H M L by bk).1
  have h72 : NC H M L := («lemma:parallelNC» G H M L h71).2.2.1
  have h77 : CO F K K := Or.inr (Or.inr (Or.inl (show K = K by bk)))
  have h78 : CO G H H := Or.inr (Or.inr (Or.inl (show H = H by bk)))
  have h79 : CO L M M := Or.inr (Or.inr (Or.inl (show M = M by bk)))
  have h84 : PR F K L M := «proposition:30» F K G H L M K H M (by bk) (by bk) (by bk) h77 h78 h79 (by bk) (by bk) (by bk)
  have h92 : PR F G K H := (show PG F K H G by bk).2
  have h93 : PR G L H M := (show PG G H M L by bk).2
  have h95 : CO K H M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K H M by bk)))))
  have h99 : PR F G M K := «lemma:collinearparallel» F G H K M (by bk) (by bk) (by bk)
  have h101 : PR G L K M := «lemma:collinearparallel» G L H M K h93 (by bk) (by bk)
  have h106 : CO G L F := «lemma:Playfair» M K G L F (by bk) (by bk)
  have h108 : NC F L M := («lemma:parallelNC» F K L M h84).2.1
  have h110 : PR M K L F := «lemma:collinearparallel» M K G F L (by bk) (by bk) (by bk)
  have h113 : PG F K M L := ⟨(show PR F K M L by bk), (show PR F L K M by bk)⟩
  have h115 : NC F K H := («lemma:parallelNC» F K H G h38).1
  have h117 : EA F K H J E N := «lemma:equalanglestransitive» F K H H K F J E N (by bk) (by bk)
  have h119 : RA K H M := «lemma:ray4» K M H (Or.inr (Or.inr ((show BE K H M by bk)))) (by bk)
  have h120 : RA K M H := «lemma:ray5» K H M h119
  have h123 : RA K F F := «lemma:ray4» K F F (Or.inr (Or.inl (show F = F by bk))) (by bk)
  have h124 : NC F K M := («lemma:parallelNC» F K M L (by bk)).1
  have h126 : EA F K M F K H := «lemma:equalangleshelper» F K M F K M F H (by bk) h123 h120
  have h127 : EA F K M J E N := «lemma:equalanglestransitive» F K M F K H J E N h126 h117
  have h130 : CO B O D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h133 : OS A B D C := ⟨O, h4, (show CO B D O by bk), (show NC B D A by bk)⟩
  have h137 : TP G H L M := «lemma:paralleldef2B» G H L M (by bk)
  have h138 : SS L M G H := h137.2.2.2
  have h141 : TP G H F K := «lemma:paralleldef2B» G H F K (by bk)
  have h142 : SS F K G H := h141.2.2.2
  have h144 : CO G H H := Or.inr (Or.inr (Or.inl (show H = H by bk)))
  have h145 : OS K G H M := ⟨H, (show BE K H M by bk), h144, (show NC G H K by bk)⟩
  have h146 : OS F G H M := «lemma:planeseparation» F K G H M h142 h145
  have h147 : OS M G H F := «lemma:oppositesidesymmetric» F G H M h146
  have h148 : OS L G H F := «lemma:planeseparation» L M G H F h138 h147
  obtain ⟨t, h149⟩ := id h148
  have h153 : CO L t F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE L t F by bk)))))
  have h156 : CO L G t := «lemma:collinear4» F L G t (by bk) (by bk) (by bk)
  have h163 : t = G := by
    have hf : (NE t G) → False := by
      intro h159
      have h160 : CO G L H := «lemma:collinear4» t G L H (by bk) (by bk) h159
      exact nc_co_false (show NC G H L by bk) (show CO G H L by bk)
    exact Classical.byContradiction hf
  have h164 : BE L G F := by have hr := (show BE L t F by bk); subst h163; exact hr
  obtain ⟨j, h167⟩ := «lemma:diagonalsmeet» F K M L (by bk)
  have h170 : EF A B C D F K M L := «axiom:paste4» A B m D F K H G e C M L O j (by bk) (by bk) h4 h5 (by bk) (by bk) (by bk) h32 (by bk) (by bk)
  have h171 : EF F K M L A B C D := «axiom:EFsymmetric» A B C D F K M L h170
  have h172 : RA K M H := «lemma:ray5» K H M h119
  have h174 : CO F K K := Or.inr (Or.inr (Or.inl (show K = K by bk)))
  have h175 : OS M F K R := «lemma:9.5» H F K R K M (by bk) h172 h174
  exact ⟨M, L, (show (PG F K M L) ∧ (EA F K M J E N) ∧ (EF F K M L A B C D) ∧ (OS M F K R) by bk)⟩

end Euclid
