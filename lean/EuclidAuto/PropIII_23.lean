import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_collinear4
import EuclidAuto.L_crossbar
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_ray1
import EuclidAuto.L_ray4
import EuclidAuto.L_samenotopposite
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_samesidetransitive
import EuclidAuto.Prop10
import EuclidAuto.Prop21
import EuclidAuto.PropIII_02
import EuclidAuto.PropIII_21
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.23» (J F P Q A B C D : 𝕄) (h1 : CI J F P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : SS C D A B) (h6 : EA A D B A C B) :
    ON D J := by
  obtain ⟨x, u, v, h7⟩ := id h5
  obtain ⟨M, h14⟩ := «proposition:10» A B (by bk)
  have h16 : IC M J := «proposition:III.02» J F P Q A B M h1 h2 h3 (by bk)
  have h21 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h22 : CO A B M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE A M B by bk))))))
  have h24 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h25 : NC A M D := «lemma:NChelper» A B D A M (by bk) h21 h22 (by bk)
  have h29 : NC M B D := «lemma:NChelper» A B D M B (by bk) h22 h24 (by bk)
  obtain ⟨G, h33⟩ := «lemma:extension» D M D M (by bk) (by bk)
  obtain ⟨H, K, h37⟩ := «postulate:line-circle» J F P Q M G h1 h16 (by bk)
  have h41 : RA M D K := ⟨G, (show BE G M K by bk), (show BE G M D by bk)⟩
  have h42 : SS D D A B := «lemma:samesidereflexive» A B D (by bk)
  have h43 : CO A M B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A M B by bk)))))
  have h44 : SS D K A B := «lemma:sameside2» D D A B M K h42 h43 h41
  have h45 : SS C K A B := «lemma:samesidetransitive» C D A B K h5 h44
  have h46 : EA A C B A K B := «proposition:III.21» J F P Q C A B K h1 h4 h2 h3 (by bk) h45
  have h47 : EA A D B A K B := «lemma:equalanglestransitive» A D B A C B A K B h6 h46
  obtain ⟨r, s, t, h49⟩ := id h44
  have h54 : NC A M K := «lemma:NChelper» A B K A M (by bk) h21 h22 (by bk)
  have h58 : NC M B K := «lemma:NChelper» A B K M B (by bk) h22 h24 (by bk)
  have h60 : (BE M K D) ∨ (D = K) ∨ (BE M D K) := «lemma:ray1» M D K h41
  have h197 : ON D J := by
    rcases h60 with h62 | h128 | h131
    · have h126 : ON D J := by
        have hf : (¬(ON D J)) → False := by
          intro h63
          have h65 : TR M A D := (show NC M A D by bk)
          have h68 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
          have h70 : RA A M B := «lemma:ray4» A B M (Or.inr (Or.inr ((show BE A M B by bk)))) (by bk)
          obtain ⟨E, h71⟩ := «lemma:crossbar» M A D K B D h65 h62 h70 h68
          have h74 : (BE A E K) ∨ (K = E) ∨ (BE A K E) := «lemma:ray1» A K E (by bk)
          have h75 : CO M K D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h62))))
          have h120 : BE A K E := by
            rcases h74 with h77 | h100 | h118
            · have h98 : BE A K E := by
                have hf : (¬(BE A K E)) → False := by
                  intro h78
                  have h82 : RA K A E := «lemma:ray4» K E A (Or.inl (show BE K E A by bk)) (by bk)
                  have h83 : SS A A M D := «lemma:samesidereflexive» M D A (by bk)
                  have h84 : SS A E M D := «lemma:sameside2» A A M D K E h83 h75 h82
                  have h87 : RA D B E := «lemma:ray4» D E B (Or.inl (show BE D E B by bk)) (by bk)
                  have h88 : SS B B M D := «lemma:samesidereflexive» M D B (by bk)
                  have h90 : CO M D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
                  have h91 : SS B E M D := «lemma:sameside2» B B M D D E h88 h90 h87
                  have h93 : SS A B M D := «lemma:samesidetransitive» A E M D B h84 (by bk)
                  have h95 : CO M D M := Or.inr (Or.inl (show M = M by bk))
                  have h96 : OS A M D B := ⟨M, (show BE A M B by bk), h95, (show NC M D A by bk)⟩
                  have h97 : ¬(OS A M D B) := «lemma:samenotopposite» A B M D h93
                  exact h97 h96
                exact Classical.byContradiction hf
              exact h98
            · have h116 : BE A K E := by
                have hf : (¬(BE A K E)) → False := by
                  intro h101
                  have h102 : BE B K D := by have hr := (show BE B E D by bk); subst h100; exact hr
                  have h103 : CO B K D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h102))))
                  have h106 : CO D B M := «lemma:collinear4» K D B M (by bk) (by bk) (by bk)
                  have h110 : CO M D A := «lemma:collinear4» B M D A (by bk) (by bk) (by bk)
                  have h113 : CO A D B := «lemma:collinear4» M A D B (by bk) (by bk) (by bk)
                  exact nc_co_false (show NC A B D by bk) (show CO A B D by bk)
                exact Classical.byContradiction hf
              exact h116
            · exact h118
          have h121 : TR D A B := (show NC D A B by bk)
          have h123 : AO A D B A K B := («proposition:21» D A B E K h121 (by bk) h120).2
          have h124 : AO A D B A D B := «lemma:angleorderrespectscongruence» A D B A K B A D B h123 h47
          have h125 : ¬(AO A D B A D B) := «lemma:angletrichotomy» A D B A D B h124
          exact h125 h124
        exact Classical.byContradiction hf
      exact h126
    · have h129 : ON D J := by have hr := (show ON K J by bk); subst h128; exact hr
      exact h129
    · have h195 : ON D J := by
        have hf : (¬(ON D J)) → False := by
          intro h132
          have h134 : TR M A K := (show NC M A K by bk)
          have h137 : RA A K K := «lemma:ray4» A K K (Or.inr (Or.inl (show K = K by bk))) (by bk)
          have h139 : RA A M B := «lemma:ray4» A B M (Or.inr (Or.inr ((show BE A M B by bk)))) (by bk)
          obtain ⟨E, h140⟩ := «lemma:crossbar» M A K D B K h134 h131 h139 h137
          have h143 : (BE A E D) ∨ (D = E) ∨ (BE A D E) := «lemma:ray1» A D E (by bk)
          have h144 : CO M D K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h131))))
          have h189 : BE A D E := by
            rcases h143 with h146 | h169 | h187
            · have h167 : BE A D E := by
                have hf : (¬(BE A D E)) → False := by
                  intro h147
                  have h151 : RA D A E := «lemma:ray4» D E A (Or.inl (show BE D E A by bk)) (by bk)
                  have h152 : SS A A M K := «lemma:samesidereflexive» M K A (by bk)
                  have h153 : SS A E M K := «lemma:sameside2» A A M K D E h152 h144 h151
                  have h156 : RA K B E := «lemma:ray4» K E B (Or.inl (show BE K E B by bk)) (by bk)
                  have h157 : SS B B M K := «lemma:samesidereflexive» M K B (by bk)
                  have h159 : CO M K K := Or.inr (Or.inr (Or.inl (show K = K by bk)))
                  have h160 : SS B E M K := «lemma:sameside2» B B M K K E h157 h159 h156
                  have h162 : SS A B M K := «lemma:samesidetransitive» A E M K B h153 (by bk)
                  have h164 : CO M K M := Or.inr (Or.inl (show M = M by bk))
                  have h165 : OS A M K B := ⟨M, (show BE A M B by bk), h164, (show NC M K A by bk)⟩
                  have h166 : ¬(OS A M K B) := «lemma:samenotopposite» A B M K h162
                  exact h166 h165
                exact Classical.byContradiction hf
              exact h167
            · have h185 : BE A D E := by
                have hf : (¬(BE A D E)) → False := by
                  intro h170
                  have h171 : BE B D K := by have hr := (show BE B E K by bk); subst h169; exact hr
                  have h172 : CO B D K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h171))))
                  have h175 : CO K B M := «lemma:collinear4» D K B M (by bk) (by bk) (by bk)
                  have h179 : CO M K A := «lemma:collinear4» B M K A (by bk) (by bk) (by bk)
                  have h182 : CO A K B := «lemma:collinear4» M A K B (by bk) (by bk) (by bk)
                  exact nc_co_false (show NC A B K by bk) (show CO A B K by bk)
                exact Classical.byContradiction hf
              exact h185
            · exact h187
          have h190 : TR K A B := (show NC K A B by bk)
          have h192 : AO A K B A D B := («proposition:21» K A B E D h190 (by bk) h189).2
          have h193 : AO A K B A K B := «lemma:angleorderrespectscongruence» A K B A D B A K B h192 (by bk)
          have h194 : ¬(AO A K B A K B) := «lemma:angletrichotomy» A K B A K B h193
          exact h194 h193
        exact Classical.byContradiction hf
      exact h195
  exact h197

end Euclid
