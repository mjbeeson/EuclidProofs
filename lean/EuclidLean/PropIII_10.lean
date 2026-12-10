import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_7
import EuclidLean.L_NCdistinct
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_erectedperpendicularunique3
import EuclidLean.L_extensionunique
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_rightangleNC
import EuclidLean.Prop10
import EuclidLean.Prop11

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.10» (J K B T N H G : 𝕄) (h1 : CI J K K B) (h2 : CI T N N B) (h3 : ON H J) (h4 : ON G J) (h5 : ON H T) (h6 : ON G T) (h7 : NE B H) (h8 : NE B G) (h9 : NE H G) :
    K = N := by
  have h10 : EE K H K B := «axiom:circle-center-radius» J K K B H h1 h3
  have h11 : EE K G K B := «axiom:circle-center-radius» J K K B G h1 h4
  have h12 : EE N H N B := «axiom:circle-center-radius» T N N B H h2 h5
  have h13 : EE N G N B := «axiom:circle-center-radius» T N N B G h2 h6
  have h14 : EE K B K G := «lemma:congruencesymmetric» K G K B h11
  have h15 : EE N B N G := «lemma:congruencesymmetric» N G N B h13
  have h16 : EE H K B K := («lemma:congruenceflip» K H K B h10).1
  have h17 : EE H N B N := («lemma:congruenceflip» N H N B h12).1
  have h18 : EE B K G K := («lemma:congruenceflip» K B K G h14).1
  have h19 : EE B N G N := («lemma:congruenceflip» N B N G h15).1
  obtain ⟨D, h20⟩ := «proposition:10» B H h7
  have h21 : BE B D H := h20.1
  have h22 : EE D B D H := h20.2
  obtain ⟨L, h23⟩ := «proposition:10» B G h8
  have h24 : BE B L G := h23.1
  have h25 : EE L B L G := h23.2
  have h26 : BE H D B := «axiom:betweennesssymmetry» B D H h21
  have h27 : NE B D := («lemma:betweennotequal» B D H h21).2.1
  have h28 : NE D B := «lemma:inequalitysymmetric» B D h27
  have h29 : NE B L := («lemma:betweennotequal» B L G h24).2.1
  have h30 : CO H D B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h26))))
  have h31 : EE D H D B := «lemma:congruencesymmetric» D B D H h22
  have h32 : EE H D B D := («lemma:congruenceflip» D H D B h31).1
  have h33 : EE B L G L := («lemma:congruenceflip» L B L G h25).1
  obtain ⟨P, h34⟩ := «proposition:11» H D B h26
  obtain ⟨Q, h35⟩ := «proposition:11» B L G h24
  have h36 : NC H D P := «lemma:rightangleNC» H D P h34
  have h37 : NE D P := («lemma:NCdistinct» H D P h36).2.1
  have h38 : NE P D := «lemma:inequalitysymmetric» D P h37
  have h39 : NC B L Q := «lemma:rightangleNC» B L Q h35
  have h40 : NE L Q := («lemma:NCdistinct» B L Q h39).2.1
  have h41 : NE Q L := «lemma:inequalitysymmetric» L Q h40
  have h52 : CO D P K := by
    have hor : (K = D) ∨ (NE K D) := Classical.byCases (fun h : K = D => Or.inl h) (fun h => Or.inr h)
    rcases hor with h43 | h47
    · have h44 : D = K := «lemma:equalitysymmetric» K D h43
      have h45 : CO D P K := Or.inr (Or.inl h44)
      exact h45
    · have h48 : NE D K := «lemma:inequalitysymmetric» K D h47
      have h49 : RR H D K := ⟨B, h26, h32, h16, h48⟩
      have h50 : CO D P K := «lemma:erectedperpendicularunique3» H D P K h34 h49
      exact h50
  have h63 : CO D P N := by
    have hor : (N = D) ∨ (NE N D) := Classical.byCases (fun h : N = D => Or.inl h) (fun h => Or.inr h)
    rcases hor with h54 | h58
    · have h55 : D = N := «lemma:equalitysymmetric» N D h54
      have h56 : CO D P N := Or.inr (Or.inl h55)
      exact h56
    · have h59 : NE D N := «lemma:inequalitysymmetric» N D h58
      have h60 : RR H D N := ⟨B, h26, h32, h17, h59⟩
      have h61 : CO D P N := «lemma:erectedperpendicularunique3» H D P N h34 h60
      exact h61
  have h74 : CO L Q K := by
    have hor : (K = L) ∨ (NE K L) := Classical.byCases (fun h : K = L => Or.inl h) (fun h => Or.inr h)
    rcases hor with h65 | h69
    · have h66 : L = K := «lemma:equalitysymmetric» K L h65
      have h67 : CO L Q K := Or.inr (Or.inl h66)
      exact h67
    · have h70 : NE L K := «lemma:inequalitysymmetric» K L h69
      have h71 : RR B L K := ⟨G, h24, h33, h18, h70⟩
      have h72 : CO L Q K := «lemma:erectedperpendicularunique3» B L Q K h35 h71
      exact h72
  have h85 : CO L Q N := by
    have hor : (N = L) ∨ (NE N L) := Classical.byCases (fun h : N = L => Or.inl h) (fun h => Or.inr h)
    rcases hor with h76 | h80
    · have h77 : L = N := «lemma:equalitysymmetric» N L h76
      have h78 : CO L Q N := Or.inr (Or.inl h77)
      exact h78
    · have h81 : NE L N := «lemma:inequalitysymmetric» N L h80
      have h82 : RR B L N := ⟨G, h24, h33, h19, h81⟩
      have h83 : CO L Q N := «lemma:erectedperpendicularunique3» B L Q N h35 h82
      exact h83
  have h145 : K = N := by
    have hf : (NE K N) → False := by
      intro h86
      have h87 : CO P D K := («lemma:collinearorder» D P K h52).1
      have h88 : CO P D N := («lemma:collinearorder» D P N h63).1
      have h89 : CO D K N := «lemma:collinear4» P D K N h87 h88 h38
      have h90 : CO Q L K := («lemma:collinearorder» L Q K h74).1
      have h91 : CO Q L N := («lemma:collinearorder» L Q N h85).1
      have h92 : CO L K N := «lemma:collinear4» Q L K N h90 h91 h41
      have h99 : NE D L := by
        intro h93
        have h94 : BE B D G := by subst h93; exact h24
        have h95 : EE D B D G := by subst h93; exact h25
        have h96 : EE D H D G := «cn:congruencetransitive» D B D H D G h22 h95
        have h97 : H = G := «lemma:extensionunique» B D H G h21 h94 h96
        have h98 : NE H G := h9
        exact h98 h97
      have h100 : NE L D := «lemma:inequalitysymmetric» D L h99
      have h101 : CO N K D := («lemma:collinearorder» D K N h89).2.2.2.2
      have h102 : CO N K L := («lemma:collinearorder» L K N h92).2.2.2.2
      have h103 : NE N K := «lemma:inequalitysymmetric» K N h86
      have h104 : CO K D L := «lemma:collinear4» N K D L h101 h102 h103
      have h105 : CO K L D := «lemma:collinear4» N K L D h102 h101 h103
      have h124 : RR L D B := by
        have hor : (K = D) ∨ (NE K D) := Classical.byCases (fun h : K = D => Or.inl h) (fun h => Or.inr h)
        rcases hor with h107 | h117
        · have h108 : D = K := «lemma:equalitysymmetric» K D h107
          have h109 : NE D N := by subst h107; exact h86
          have h110 : RR H D N := ⟨B, h26, h32, h17, h109⟩
          have h111 : RR B D N := «lemma:collinearright» H D N B h110 h30 h27
          have h112 : RR N D B := «lemma:8.2» B D N h111
          have h113 : CO L D N := by subst h107; exact h92
          have h114 : CO N D L := («lemma:collinearorder» L D N h113).2.2.2.2
          have h115 : RR L D B := «lemma:collinearright» N D B L h112 h114 h100
          exact h115
        · have h118 : NE D K := «lemma:inequalitysymmetric» K D h117
          have h119 : RR H D K := ⟨B, h26, h32, h16, h118⟩
          have h120 : RR B D K := «lemma:collinearright» H D K B h119 h30 h27
          have h121 : RR K D B := «lemma:8.2» B D K h120
          have h122 : RR L D B := «lemma:collinearright» K D B L h121 h104 h100
          exact h122
      have h143 : RR B L D := by
        have hor : (K = L) ∨ (NE K L) := Classical.byCases (fun h : K = L => Or.inl h) (fun h => Or.inr h)
        rcases hor with h126 | h136
        · have h127 : L = K := «lemma:equalitysymmetric» K L h126
          have h128 : NE L N := by subst h126; exact h86
          have h129 : RR B L N := ⟨G, h24, h33, h19, h128⟩
          have h130 : RR N L B := «lemma:8.2» B L N h129
          have h131 : CO D L N := by subst h126; exact h89
          have h132 : CO N L D := («lemma:collinearorder» D L N h131).2.2.2.2
          have h133 : RR D L B := «lemma:collinearright» N L B D h130 h132 h99
          have h134 : RR B L D := «lemma:8.2» D L B h133
          exact h134
        · have h137 : NE L K := «lemma:inequalitysymmetric» K L h136
          have h138 : RR B L K := ⟨G, h24, h33, h18, h137⟩
          have h139 : RR K L B := «lemma:8.2» B L K h138
          have h140 : RR D L B := «lemma:collinearright» K L B D h139 h105 h99
          have h141 : RR B L D := «lemma:8.2» D L B h140
          exact h141
      have h144 : ¬(RR B L D) := «lemma:8.7» L D B h124
      exact h144 h143
    exact Classical.byContradiction hf
  exact h145

end Euclid
