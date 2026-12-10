import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_7
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearright
import EuclidAuto.L_erectedperpendicularunique3
import EuclidAuto.L_extensionunique
import EuclidAuto.L_rightangleNC
import EuclidAuto.Prop10
import EuclidAuto.Prop11
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.10» (J K B T N H G : 𝕄) (h1 : CI J K K B) (h2 : CI T N N B) (h3 : ON H J) (h4 : ON G J) (h5 : ON H T) (h6 : ON G T) (h7 : NE B H) (h8 : NE B G) (h9 : NE H G) :
    K = N := by
  have h10 : EE K H K B := «axiom:circle-center-radius» J K K B H h1 h3
  have h11 : EE K G K B := «axiom:circle-center-radius» J K K B G h1 h4
  have h12 : EE N H N B := «axiom:circle-center-radius» T N N B H h2 h5
  have h13 : EE N G N B := «axiom:circle-center-radius» T N N B G h2 h6
  obtain ⟨D, h20⟩ := «proposition:10» B H h7
  obtain ⟨L, h23⟩ := «proposition:10» B G h8
  have h30 : CO H D B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H D B by bk)))))
  obtain ⟨P, h34⟩ := «proposition:11» H D B (by bk)
  obtain ⟨Q, h35⟩ := «proposition:11» B L G (by bk)
  have h36 : NC H D P := «lemma:rightangleNC» H D P h34
  have h39 : NC B L Q := «lemma:rightangleNC» B L Q h35
  have h52 : CO D P K := by
    have hor : (K = D) ∨ (NE K D) := Classical.byCases (fun h : K = D => Or.inl h) (fun h => Or.inr h)
    rcases hor with h43 | h47
    · have h45 : CO D P K := Or.inr (Or.inl (show D = K by bk))
      exact h45
    · have h49 : RR H D K := ⟨B, (show BE H D B by bk), (show EE H D B D by bk), (show EE H K B K by bk), (show NE D K by bk)⟩
      have h50 : CO D P K := «lemma:erectedperpendicularunique3» H D P K h34 h49
      exact h50
  have h63 : CO D P N := by
    have hor : (N = D) ∨ (NE N D) := Classical.byCases (fun h : N = D => Or.inl h) (fun h => Or.inr h)
    rcases hor with h54 | h58
    · have h56 : CO D P N := Or.inr (Or.inl (show D = N by bk))
      exact h56
    · have h60 : RR H D N := ⟨B, (show BE H D B by bk), (show EE H D B D by bk), (show EE H N B N by bk), (show NE D N by bk)⟩
      have h61 : CO D P N := «lemma:erectedperpendicularunique3» H D P N h34 h60
      exact h61
  have h74 : CO L Q K := by
    have hor : (K = L) ∨ (NE K L) := Classical.byCases (fun h : K = L => Or.inl h) (fun h => Or.inr h)
    rcases hor with h65 | h69
    · have h67 : CO L Q K := Or.inr (Or.inl (show L = K by bk))
      exact h67
    · have h71 : RR B L K := ⟨G, (show BE B L G by bk), (show EE B L G L by bk), (show EE B K G K by bk), (show NE L K by bk)⟩
      have h72 : CO L Q K := «lemma:erectedperpendicularunique3» B L Q K h35 h71
      exact h72
  have h85 : CO L Q N := by
    have hor : (N = L) ∨ (NE N L) := Classical.byCases (fun h : N = L => Or.inl h) (fun h => Or.inr h)
    rcases hor with h76 | h80
    · have h78 : CO L Q N := Or.inr (Or.inl (show L = N by bk))
      exact h78
    · have h82 : RR B L N := ⟨G, (show BE B L G by bk), (show EE B L G L by bk), (show EE B N G N by bk), (show NE L N by bk)⟩
      have h83 : CO L Q N := «lemma:erectedperpendicularunique3» B L Q N h35 h82
      exact h83
  have h145 : K = N := by
    have hf : (NE K N) → False := by
      intro h86
      have h89 : CO D K N := «lemma:collinear4» P D K N (by bk) (by bk) (by bk)
      have h92 : CO L K N := «lemma:collinear4» Q L K N (by bk) (by bk) (by bk)
      have h99 : NE D L := by
        intro h93
        have h94 : BE B D G := by have hr := (show BE B L G by bk); subst h93; exact hr
        have h95 : EE D B D G := by have hr := (show EE L B L G by bk); subst h93; exact hr
        have h96 : EE D H D G := «cn:congruencetransitive» D B D H D G (by bk) h95
        have h97 : H = G := «lemma:extensionunique» B D H G (by bk) h94 h96
        exact (show NE H G by bk) h97
      have h104 : CO K D L := «lemma:collinear4» N K D L (by bk) (by bk) (by bk)
      have h105 : CO K L D := «lemma:collinear4» N K L D (by bk) (by bk) (by bk)
      have h124 : RR L D B := by
        have hor : (K = D) ∨ (NE K D) := Classical.byCases (fun h : K = D => Or.inl h) (fun h => Or.inr h)
        rcases hor with h107 | h117
        · have h109 : NE D N := by subst h107; exact h86
          have h110 : RR H D N := ⟨B, (show BE H D B by bk), (show EE H D B D by bk), (show EE H N B N by bk), h109⟩
          have h111 : RR B D N := «lemma:collinearright» H D N B h110 h30 (by bk)
          have h112 : RR N D B := «lemma:8.2» B D N h111
          have h113 : CO L D N := by subst h107; exact h92
          have h115 : RR L D B := «lemma:collinearright» N D B L h112 (by bk) (by bk)
          exact h115
        · have h119 : RR H D K := ⟨B, (show BE H D B by bk), (show EE H D B D by bk), (show EE H K B K by bk), (show NE D K by bk)⟩
          have h120 : RR B D K := «lemma:collinearright» H D K B h119 h30 (by bk)
          have h121 : RR K D B := «lemma:8.2» B D K h120
          have h122 : RR L D B := «lemma:collinearright» K D B L h121 h104 (by bk)
          exact h122
      have h143 : RR B L D := by
        have hor : (K = L) ∨ (NE K L) := Classical.byCases (fun h : K = L => Or.inl h) (fun h => Or.inr h)
        rcases hor with h126 | h136
        · have h128 : NE L N := by subst h126; exact h86
          have h129 : RR B L N := ⟨G, (show BE B L G by bk), (show EE B L G L by bk), (show EE B N G N by bk), h128⟩
          have h130 : RR N L B := «lemma:8.2» B L N h129
          have h131 : CO D L N := by subst h126; exact h89
          have h133 : RR D L B := «lemma:collinearright» N L B D h130 (by bk) h99
          have h134 : RR B L D := «lemma:8.2» D L B h133
          exact h134
        · have h138 : RR B L K := ⟨G, (show BE B L G by bk), (show EE B L G L by bk), (show EE B K G K by bk), (show NE L K by bk)⟩
          have h139 : RR K L B := «lemma:8.2» B L K h138
          have h140 : RR D L B := «lemma:collinearright» K L B D h139 h105 h99
          have h141 : RR B L D := «lemma:8.2» D L B h140
          exact h141
      have h144 : ¬(RR B L D) := «lemma:8.7» L D B h124
      exact h144 h143
    exact Classical.byContradiction hf
  exact h145

end Euclid
