import EuclidAuto.Basic
import EuclidAuto.L_3_7b
import EuclidAuto.L_NChelper
import EuclidAuto.L_Playfair
import EuclidAuto.L_RTcongruence
import EuclidAuto.L_RTsymmetric
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_congruencetransitive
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
import EuclidAuto.L_samesidecollinear
import EuclidAuto.Prop10
import EuclidAuto.Prop14
import EuclidAuto.Prop29C
import EuclidAuto.Prop30
import EuclidAuto.Prop42B
import EuclidAuto.Prop44
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:45» (J E N A B D C O R K S : 𝕄) (h1 : NC J E N) (h2 : NC A B D) (h3 : NC C B D) (h4 : BE A O C) (h5 : BE B O D) (h6 : NE R K) (h7 : NC K R S) :
    ∃ X Z U, (PG X K Z U) ∧ (EA X K Z J E N) ∧ (EF X K Z U A B C D) ∧ (RA K R Z) ∧ (SS X S K Z) := by
  obtain ⟨m, h9⟩ := «proposition:10» B D (by bk)
  have h13 : MI B m D := ⟨(show BE B m D by bk), (show EE B m m D by bk)⟩
  obtain ⟨P, h15⟩ := «lemma:extension» R K B m h6 (by bk)
  have h19 : TR A B D := h2
  obtain ⟨H, h24⟩ := «lemma:extension» P K P K (by bk) (by bk)
  have h28 : MI P K H := ⟨(show BE P K H by bk), (show EE P K K H by bk)⟩
  have h32 : EE K H B m := «lemma:congruencetransitive» K H P K B m (by bk) (by bk)
  have h34 : EE K H m D := «lemma:congruencetransitive» K H B m m D h32 (by bk)
  have h36 : CO P K H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P K H by bk)))))
  have h37 : CO P K R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P K R by bk)))))
  have h39 : CO K H R := «lemma:collinear4» P K H R h36 h37 (by bk)
  have h43 : CO R K K := Or.inr (Or.inr (Or.inl (show K = K by bk)))
  have h46 : NC H K S := «lemma:NChelper» R K S H K (by bk) (by bk) h43 (by bk)
  obtain ⟨F, G, h48⟩ := «proposition:42B» A B D m J E N P K H S h19 (by bk) (by bk) h28 h34 (by bk)
  have h54 : TR D B C := (show NC D B C by bk)
  have h55 : PR F K H G := (show PG F K H G by bk).1
  have h56 : NC K H G := («lemma:parallelNC» F K H G h55).2.2.1
  obtain ⟨M, L, e, h59⟩ := «proposition:44» D B C J E N G H K h54 (by bk) (by bk)
  have h62 : BE B e C := (show MI B e C by bk).1
  have h67 : EA H K F G H M := «lemma:equalanglestransitive» H K F J E N G H M (by bk) (by bk)
  have h68 : PR F K H G := (show PG F K H G by bk).1
  obtain ⟨s, h71⟩ := «lemma:extension» H K H K (by bk) (by bk)
  have h72 : PR F G K H := (show PG F K H G by bk).2
  have h74 : TP K H F G := «lemma:paralleldef2B» K H F G (by bk)
  have h75 : SS F G K H := h74.2.2.2
  have h76 : RT F K H K H G := («proposition:29C» K F H G P (by bk) h75 (by bk)).2
  have h78 : NC H K F := «lemma:equalanglesNC» G H M H K F (by bk)
  have h81 : EA F K H G H M := «lemma:equalanglestransitive» F K H H K F G H M (by bk) h67
  have h82 : RT G H M K H G := «lemma:RTcongruence» F K H K H G G H M h76 h81
  have h83 : RT K H G G H M := «lemma:RTsymmetric» G H M K H G h82
  have h90 : RA H G G := «lemma:ray4» H G G (Or.inr (Or.inl (show G = G by bk))) (by bk)
  have h92 : BE K H M := («proposition:14» K H G G M (by bk) h90 (by bk)).2
  have h97 : NC G H M := «lemma:equalanglesNC» F K H G H M h81
  have h99 : PR G H M L := (show PG G H M L by bk).1
  have h100 : NC H M L := («lemma:parallelNC» G H M L h99).2.2.1
  have h105 : CO F K K := Or.inr (Or.inr (Or.inl (show K = K by bk)))
  have h106 : CO G H H := Or.inr (Or.inr (Or.inl (show H = H by bk)))
  have h107 : CO L M M := Or.inr (Or.inr (Or.inl (show M = M by bk)))
  have h112 : PR F K L M := «proposition:30» F K G H L M K H M (by bk) (by bk) (by bk) h105 h106 h107 (by bk) (by bk) (by bk)
  have h120 : PR F G K H := (show PG F K H G by bk).2
  have h121 : PR G L H M := (show PG G H M L by bk).2
  have h123 : CO K H M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K H M by bk)))))
  have h127 : PR F G M K := «lemma:collinearparallel» F G H K M (by bk) (by bk) (by bk)
  have h129 : PR G L K M := «lemma:collinearparallel» G L H M K h121 (by bk) (by bk)
  have h134 : CO G L F := «lemma:Playfair» M K G L F (by bk) (by bk)
  have h136 : NC F L M := («lemma:parallelNC» F K L M h112).2.1
  have h138 : PR M K L F := «lemma:collinearparallel» M K G F L (by bk) (by bk) (by bk)
  have h141 : PG F K M L := ⟨(show PR F K M L by bk), (show PR F L K M by bk)⟩
  have h143 : NC F K H := («lemma:parallelNC» F K H G h68).1
  have h145 : EA F K H J E N := «lemma:equalanglestransitive» F K H H K F J E N (by bk) (by bk)
  have h147 : RA K H M := «lemma:ray4» K M H (Or.inr (Or.inr ((show BE K H M by bk)))) (by bk)
  have h148 : RA K M H := «lemma:ray5» K H M h147
  have h151 : RA K F F := «lemma:ray4» K F F (Or.inr (Or.inl (show F = F by bk))) (by bk)
  have h152 : NC F K M := («lemma:parallelNC» F K M L (by bk)).1
  have h154 : EA F K M F K H := «lemma:equalangleshelper» F K M F K M F H (by bk) h151 h148
  have h155 : EA F K M J E N := «lemma:equalanglestransitive» F K M F K H J E N h154 h145
  have h158 : CO B O D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h161 : OS A B D C := ⟨O, h4, (show CO B D O by bk), (show NC B D A by bk)⟩
  have h165 : TP G H L M := «lemma:paralleldef2B» G H L M (by bk)
  have h166 : SS L M G H := h165.2.2.2
  have h169 : TP G H F K := «lemma:paralleldef2B» G H F K (by bk)
  have h170 : SS F K G H := h169.2.2.2
  have h172 : CO G H H := Or.inr (Or.inr (Or.inl (show H = H by bk)))
  have h173 : OS K G H M := ⟨H, (show BE K H M by bk), h172, (show NC G H K by bk)⟩
  have h174 : OS F G H M := «lemma:planeseparation» F K G H M h170 h173
  have h175 : OS M G H F := «lemma:oppositesidesymmetric» F G H M h174
  have h176 : OS L G H F := «lemma:planeseparation» L M G H F h166 h175
  obtain ⟨t, h177⟩ := id h176
  have h181 : CO L t F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE L t F by bk)))))
  have h184 : CO L G t := «lemma:collinear4» F L G t (by bk) (by bk) (by bk)
  have h191 : t = G := by
    have hf : (NE t G) → False := by
      intro h187
      have h188 : CO G L H := «lemma:collinear4» t G L H (by bk) (by bk) h187
      exact nc_co_false (show NC G H L by bk) (show CO G H L by bk)
    exact Classical.byContradiction hf
  have h192 : BE L G F := by have hr := (show BE L t F by bk); subst h191; exact hr
  obtain ⟨j, h195⟩ := «lemma:diagonalsmeet» F K M L (by bk)
  have h198 : EF A B C D F K M L := «axiom:paste4» A B m D F K H G e C M L O j (by bk) (by bk) h4 h5 (by bk) (by bk) (by bk) h62 (by bk) (by bk)
  have h199 : EF F K M L A B C D := «axiom:EFsymmetric» A B C D F K M L h198
  have h203 : BE P K M := «lemma:3.7b» P K H M (by bk) (by bk)
  have h205 : RA K R M := ⟨P, h203, (show BE P K R by bk)⟩
  have h208 : CO K H M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K H M by bk)))))
  have h209 : SS F S K M := «lemma:samesidecollinear» F S K H M (by bk) h208 (by bk)
  exact ⟨F, M, L, (show (PG F K M L) ∧ (EA F K M J E N) ∧ (EF F K M L A B C D) ∧ (RA K R M) ∧ (SS F S K M) by bk)⟩

end Euclid
