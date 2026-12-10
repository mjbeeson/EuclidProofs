import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_8_7
import EuclidAuto.L_Playfair
import EuclidAuto.L_altitudeofrighttriangle
import EuclidAuto.L_betweennesspreserved
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_collinearright
import EuclidAuto.L_equaltorightisright
import EuclidAuto.L_erectedperpendicularunique
import EuclidAuto.L_parallelNC
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesideflip
import EuclidAuto.L_squareparallelogram
import EuclidAuto.L_twoperpsparallel
import EuclidAuto.Prop12
import EuclidAuto.Prop29C
import EuclidAuto.Prop34
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:47A» (A B C E D : 𝕄) (h1 : TR A B C) (h2 : RR B A C) (h3 : SQ B C E D) (h4 : OS D C B A) :
    ∃ X Y, (PG B X Y D) ∧ (BE B X C) ∧ (PG X C E Y) ∧ (BE D Y E) ∧ (BE Y X A) ∧ (RR D Y A) := by
  obtain ⟨N, h5⟩ := id h4
  have h8 : RR C A B := «lemma:8.2» B A C h2
  have h9 : NC C A B := «lemma:rightangleNC» C A B h8
  have h11 : NC A B C := h1
  have h13 : EE B C E D := h3.1
  have h14 : NE E D := «axiom:nocollapse» B C E D (by bk) h13
  obtain ⟨q, h17⟩ := (show OS D C B A by bk)
  have h21 : PG B C E D := «lemma:squareparallelogram» B C E D h3
  have h22 : PR B C E D := h21.1
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h23'⟩ := id h22
  have h23 : ¬(ME B C E D) := h23'.2.2.2.2.2.2.2.2.1
  have h30 : NE A E := by
    intro h24
    have h25 : BE D q E := by have hr := (show BE D q A by bk); subst h24; exact hr
    have h26 : CO D q E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25))))
    have h29 : ME B C E D := ⟨q, (show NE B C by bk), h14, (show CO B C q by bk), (show CO E D q by bk)⟩
    exact h23 h29
  have h45 : NC D E A := by
    have hf : (CO D E A) → False := by
      intro h31
      have h33 : CO D q A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D q A by bk)))))
      have h36 : CO A E q := «lemma:collinear4» D A E q (by bk) (by bk) (by bk)
      have h40 : CO A E D := «lemma:collinear4» q A E D (by bk) (by bk) (by bk)
      have h42 : CO E D q := «lemma:collinear4» A E D q h40 (by bk) h30
      have h44 : ME B C E D := ⟨q, (show NE B C by bk), h14, (show CO B C q by bk), h42⟩
      exact h23 h44
    exact nc_of_not_co hf
  obtain ⟨L, h48⟩ := «proposition:12» D E A (by bk) h45
  obtain ⟨p, h49⟩ := id h48
  have h53 : RR A L p := «lemma:8.2» p L A (by bk)
  have h61 : NE B N := by
    intro h54
    have h55 : BE D B A := by have hr := (show BE D N A by bk); subst h54; exact hr
    have h56 : CO D B A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h55))))
    have h57 : RR D B C := h3.2.2.2.1
    have h58 : RR A B C := «lemma:collinearright» D B C A h57 h56 (by bk)
    have h59 : ¬(RR C A B) := «lemma:8.7» A B C h58
    have h60 : RR C A B := «lemma:8.2» B A C h2
    exact h59 h60
  have h63 : PR B C E D := (show PG B C E D by bk).1
  have h68 : PR D E N B := «lemma:collinearparallel» D E C B N (by bk) (by bk) (by bk)
  have h70 : TP D E B N := «lemma:paralleldef2B» D E B N (by bk)
  have h71 : SS B N D E := h70.2.2.2
  have h73 : CO D D E := Or.inl (show D = D by bk)
  have h75 : RA D N A := «lemma:ray4» D A N (Or.inr (Or.inr ((show BE D N A by bk)))) (by bk)
  have h76 : SS B A D E := «lemma:sameside2» B N D E D A h71 h73 h75
  have h77 : SS B A E D := «lemma:samesideflip» B A D E h76
  have h98 : NE D L := by
    intro h79
    have h80 : RR A D p := by subst h79; exact h53
    have h81 : RR p D A := «lemma:8.2» A D p h80
    have h83 : RR E D A := «lemma:collinearright» p D A E h81 (by bk) h14
    have h84 : RR E D B := h3.2.2.2.2.2.2
    have h86 : RA D A B := «lemma:erectedperpendicularunique» E D A B h83 h84 (by bk)
    have h87 : CO D A B := «lemma:rayimpliescollinear» D A B h86
    have h89 : CO D N A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D N A by bk)))))
    have h93 : CO D B N := «lemma:collinear4» A D B N (by bk) (by bk) (by bk)
    have h96 : CO B C D := «lemma:collinear4» N B C D (by bk) (by bk) (by bk)
    exact nc_co_false (show NC B C D by bk) h96
  have h102 : PR B C L D := «lemma:collinearparallel» B C E D L (by bk) (by bk) (by bk)
  have h104 : TP B C L D := «lemma:paralleldef2B» B C L D h102
  have h105 : SS L D B C := h104.2.2.2
  have h106 : NC B C D := («lemma:parallelNC» B C D E (by bk)).1
  have h108 : OS D B C A := ⟨N, (show BE D N A by bk), (show CO B C N by bk), h106⟩
  have h109 : OS L B C A := «lemma:planeseparation» L D B C A h105 h108
  obtain ⟨M, h110⟩ := id h109
  have h116 : RA L M A := «lemma:ray4» L A M (Or.inr (Or.inr ((show BE L M A by bk)))) (by bk)
  have h117 : RA L A M := «lemma:ray5» L M A h116
  have h118 : RR E D B := h3.2.2.2.2.2.2
  have h123 : CO D p L := «lemma:collinear4» E D p L (by bk) (by bk) (by bk)
  have h125 : RR D L A := «lemma:collinearright» p L A D (by bk) (by bk) h98
  have h126 : RR D L M := «lemma:8.3» D L A M h125 h117
  have h132 : NE B M := by
    intro h127
    have h128 : RR D L B := by subst h127; exact h126
    have h129 : RR L D B := «lemma:collinearright» E D B L h118 (by bk) (by bk)
    have h130 : RR B D L := «lemma:8.2» L D B h129
    have h131 : ¬(RR B D L) := «lemma:8.7» D L B h128
    exact h131 h130
  have h136 : PR L D M B := «lemma:collinearparallel» L D C B M (by bk) (by bk) (by bk)
  have h141 : TP D L B M := «lemma:paralleldef2B» D L B M (by bk)
  have h142 : SS B M D L := h141.2.2.2
  have h144 : RR L D B := «lemma:collinearright» E D B L h118 (by bk) (by bk)
  have h145 : RR B D L := «lemma:8.2» L D B h144
  have h146 : PR B D L M := «lemma:twoperpsparallel» B D L M h145 h126 h142
  have h148 : PG B M L D := ⟨(show PR B M L D by bk), (show PR B D M L by bk)⟩
  have h150 : TP M L B D := «lemma:paralleldef2B» M L B D (by bk)
  have h151 : SS B D M L := h150.2.2.2
  have h154 : EA A M B M L D := («proposition:29C» M B L D A (by bk) h151 (by bk)).1
  have h155 : RR M L D := «lemma:8.2» D L M h126
  have h156 : RR A M B := «lemma:equaltorightisright» M L D A M B h155 h154
  have h158 : CO B C B := Or.inr (Or.inl (show B = B by bk))
  have h159 : BE B M C := «lemma:altitudeofrighttriangle» B A C M B h2 h156 h158 (by bk)
  have h164 : NE M C := by
    intro h160
    have h162 : RR A C B := by subst h160; exact h156
    have h163 : ¬(RR B A C) := «lemma:8.7» A C B h162
    exact h163 h2
  have h181 : NE L E := by
    intro h165
    have h167 : PR B D C E := (show PG B C E D by bk).2
    have h169 : PR M E B D := by have hr := (show PR M L B D by bk); subst h165; exact hr
    have h174 : CO E C M := «lemma:Playfair» B D E C M (by bk) (by bk)
    have h178 : CO C E B := «lemma:collinear4» M C E B (by bk) (by bk) (by bk)
    have h180 : NC B C E := («lemma:parallelNC» B C E D (by bk)).1
    exact nc_co_false h180 (show CO B C E by bk)
  have h182 : PR B M L D := h148.1
  have h186 : PR B M E L := «lemma:collinearparallel» B M D L E (by bk) (by bk) (by bk)
  have h190 : PR E L C M := «lemma:collinearparallel» E L B M C (by bk) (by bk) (by bk)
  have h195 : RR E L M := «lemma:collinearright» D L M E (by bk) (by bk) (by bk)
  have h196 : RR M L E := «lemma:8.2» E L M h195
  have h197 : RR C E D := h3.2.2.2.2.2.1
  have h198 : RR D E C := «lemma:8.2» C E D h197
  have h201 : RR L E C := «lemma:collinearright» D E C L h198 (by bk) (by bk)
  have h204 : TP L E M C := «lemma:paralleldef2B» L E M C (by bk)
  have h205 : SS M C L E := h204.2.2.2
  have h206 : PR M L E C := «lemma:twoperpsparallel» M L E C h196 h201 h205
  have h208 : PG M C E L := ⟨(show PR M C E L by bk), (show PR M L C E by bk)⟩
  have h209 : EE B M D L := («proposition:34» B M L D h148).2.1
  have h210 : EE M C L E := («proposition:34» M C E L h208).2.1
  have h211 : EE B C D E := («proposition:34» B C E D (by bk)).2.1
  have h213 : BE D L E := «lemma:betweennesspreserved» B M D L C E h209 h211 h210 (by bk)
  exact ⟨M, L, (show (PG B M L D) ∧ (BE B M C) ∧ (PG M C E L) ∧ (BE D L E) ∧ (BE L M A) ∧ (RR D L A) by bk)⟩

end Euclid
