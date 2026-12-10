import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_doublereverse
import EuclidAuto.L_droppedperpendicularunique
import EuclidAuto.L_extension
import EuclidAuto.L_extensionunique
import EuclidAuto.L_fiveline
import EuclidAuto.L_interior5
import EuclidAuto.L_layoffunique
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray4
import EuclidAuto.Prop12
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:07» (A B C D : 𝕄) (h1 : NE A B) (h2 : EE C A D A) (h3 : EE C B D B) (h4 : SS C D A B) :
    C = D := by
  obtain ⟨v1_X, v2_U, v3_V, h5'⟩ := id h4
  have h5 : NC A B C := h5'.2.2.2.2.1
  obtain ⟨F, h6⟩ := «proposition:12» A B C h1 h5
  obtain ⟨H, h7⟩ := id h6
  have h12 : NE C F := by
    intro h10
    have h11 : CO A B C := by have hr := (show CO A B F by bk); subst h10; exact hr
    exact nc_co_false h5 h11
  obtain ⟨E, h15⟩ := «lemma:extension» C F F C (by bk) (by bk)
  have h48 : EE A C A E := by
    have hor : (A = F) ∨ (NE A F) := Classical.byCases (fun h : A = F => Or.inl h) (fun h => Or.inr h)
    rcases hor with h19 | h24
    · have h21 : EE A E A C := by have hr := (show EE F E F C by bk); subst h19; exact hr
      exact (show EE A C A E by bk)
    · have h30 : CO A F H := «lemma:collinear4» B A F H (by bk) (by bk) (by bk)
      have h33 : RR A F C := «lemma:collinearright» H F C A (by bk) (by bk) h24
      have h34 : RR C F A := «lemma:8.2» A F C h33
      obtain ⟨P, h35⟩ := id h34
      have h42 : EE F E P F := «lemma:congruencetransitive» F E C F P F (by bk) (by bk)
      have h44 : E = P := «lemma:extensionunique» C F E P (by bk) (by bk) (by bk)
      have h45 : EE C A E A := by have hr := (show EE C A P A by bk); subst h44; exact hr
      exact (show EE A C A E by bk)
  have h80 : EE B C B E := by
    have hor : (B = F) ∨ (NE B F) := Classical.byCases (fun h : B = F => Or.inl h) (fun h => Or.inr h)
    rcases hor with h50 | h55
    · have h52 : EE B E B C := by have hr := (show EE F E F C by bk); subst h50; exact hr
      exact (show EE B C B E by bk)
    · have h62 : CO B F H := «lemma:collinear4» A B F H (by bk) (by bk) (by bk)
      have h65 : RR B F C := «lemma:collinearright» H F C B (by bk) (by bk) h55
      have h66 : RR C F B := «lemma:8.2» B F C h65
      obtain ⟨P, h67⟩ := id h66
      have h74 : EE F E P F := «lemma:congruencetransitive» F E C F P F (by bk) (by bk)
      have h76 : E = P := «lemma:extensionunique» C F E P (by bk) (by bk) (by bk)
      have h77 : EE C B E B := by have hr := (show EE C B P B by bk); subst h76; exact hr
      exact (show EE B C B E by bk)
  have h81 : OS C A B E := ⟨F, (show BE C F E by bk), (show CO A B F by bk), h5⟩
  have h83 : OS D A B E := «lemma:planeseparation» D C A B E (by bk) h81
  obtain ⟨G, h84⟩ := id h83
  have h89 : EE E A C A := («lemma:doublereverse» A C A E (by bk)).1
  have h91 : EE A E D A := «lemma:congruencetransitive» A E C A D A (by bk) (by bk)
  have h94 : EE B D B C := («lemma:doublereverse» C B D B h3).1
  have h95 : EE B D B E := «lemma:congruencetransitive» B D B C B E h94 h80
  have h99 : (A = B) ∨ (A = G) ∨ (B = G) ∨ (BE B A G) ∨ (BE A B G) ∨ (BE A G B) := (show CO A B G by bk)
  have h137 : EE G D G E := by
    rcases h99 with h101 | h106 | h110 | h114 | h122 | h130
    · have h104 : EE G D G E := by
        have hf : (¬(EE G D G E)) → False := by
          intro h102
          exact (show NE A B by bk) h101
        exact Classical.byContradiction hf
      exact h104
    · have h108 : EE G D G E := by have hr := (show EE A D A E by bk); subst h106; exact hr
      exact h108
    · have h112 : EE G D G E := by subst h110; exact h95
      exact h112
    · have h119 : EE D G E G := «axiom:5-line» A G A G B D B E (by bk) (by bk) (by bk) h114 h114 (by bk)
      exact (show EE G D G E by bk)
    · have h127 : EE D G E G := «axiom:5-line» B G B G A D A E (by bk) (by bk) (by bk) h122 h122 (by bk)
      exact (show EE G D G E by bk)
    · have h135 : EE G D G E := «lemma:interior5» A G B A G B D E h130 h130 (by bk) (by bk) (by bk) (by bk)
      exact h135
  have h268 : F = G := by
    have hor : (A = G) ∨ (NE A G) := Classical.byCases (fun h : A = G => Or.inl h) (fun h => Or.inr h)
    rcases hor with h141 | h193
    · have h143 : EE E G D G := («lemma:doublereverse» G D G E h137).1
      have h144 : EE E B D B := («lemma:doublereverse» B D B E (by bk)).1
      have h147 : NE G B := by
        intro h145
        have h146 : A = B := by subst h141; exact h145
        exact h1 h146
      have h148 : RR E G B := ⟨D, (show BE E G D by bk), h143, h144, h147⟩
      have h150 : EE E F C F := («lemma:doublereverse» F E F C (by bk)).2
      have h151 : EE E B C B := («lemma:doublereverse» B C B E h80).1
      have h182 : NE F B := by
        intro h152
        have h155 : BE E A D := by have hr := (show BE E G D by bk); subst h141; exact hr
        have h159 : RR E A B := ⟨D, h155, (show EE E A D A by bk), (show EE E B D B by bk), (show NE A B by bk)⟩
        have h160 : RR B A E := «lemma:8.2» E A B h159
        have h161 : BE E B C := by have hr := (show BE E F C by bk); subst h152; exact hr
        have h165 : RR E B A := ⟨C, h161, (show EE E B C B by bk), (show EE E A C A by bk), (show NE B A by bk)⟩
        obtain ⟨J, h166⟩ := «lemma:extension» B A A B (by bk) (by bk)
        have h168 : RA B A J := «lemma:ray4» B J A (Or.inr (Or.inr ((show BE B A J by bk)))) (by bk)
        have h169 : RR E B J := «lemma:8.3» E B A J h165 h168
        have h170 : RR J B E := «lemma:8.2» E B J h169
        have h171 : CO A B J := Or.inr (Or.inr (Or.inr (Or.inl (show BE B A J by bk))))
        have h174 : RR B A E := «lemma:8.2» E A B (by bk)
        have h177 : RR J A E := «lemma:collinearright» B A E J h174 (by bk) (by bk)
        have h180 : A = B := «lemma:droppedperpendicularunique» J A E B h177 (by bk) (by bk)
        exact (show NE A B by bk) h180
      have h183 : RR E F B := ⟨C, (show BE E F C by bk), h150, h151, h182⟩
      have h184 : RR B G E := «lemma:8.2» E G B h148
      have h185 : RR B F E := «lemma:8.2» E F B h183
      have h189 : CO B G F := «lemma:collinear4» A B G F (by bk) (by bk) (by bk)
      have h190 : G = F := «lemma:droppedperpendicularunique» B G E F h184 h185 h189
      exact (show F = G by bk)
    · have h266 : F = G := by
        have hor : (A = F) ∨ (NE A F) := Classical.byCases (fun h : A = F => Or.inl h) (fun h => Or.inr h)
        rcases hor with h195 | h245
        · have h196 : NE F B := by subst h195; exact h1
          have h198 : EE E B C B := («lemma:doublereverse» B C B E h80).1
          have h200 : RR E F B := ⟨C, (show BE E F C by bk), (show EE E F C F by bk), h198, h196⟩
          have h201 : RR B F E := «lemma:8.2» E F B h200
          have h232 : NE B G := by
            intro h202
            have h205 : BE E B D := by have hr := (show BE E G D by bk); subst h202; exact hr
            have h209 : RR E B A := ⟨D, h205, (show EE E B D B by bk), (show EE E A D A by bk), (show NE B A by bk)⟩
            have h210 : RR A B E := «lemma:8.2» E B A h209
            have h211 : BE E A C := by have hr := (show BE E F C by bk); subst h195; exact hr
            have h214 : RR E A B := ⟨C, h211, (show EE E A C A by bk), (show EE E B C B by bk), h1⟩
            obtain ⟨K, h215⟩ := «lemma:extension» A B B A h1 (by bk)
            have h217 : RA A B K := «lemma:ray4» A K B (Or.inr (Or.inr ((show BE A B K by bk)))) h1
            have h218 : RR E A K := «lemma:8.3» E A B K h214 h217
            have h219 : RR K A E := «lemma:8.2» E A K h218
            have h220 : CO B A K := Or.inr (Or.inr (Or.inr (Or.inl (show BE A B K by bk))))
            have h223 : RR A B E := «lemma:8.2» E B A (by bk)
            have h226 : RR K B E := «lemma:collinearright» A B E K h223 (by bk) (by bk)
            have h229 : B = A := «lemma:droppedperpendicularunique» K B E A h226 (by bk) (by bk)
            exact (show NE B A by bk) h229
          have h234 : EE E G D G := («lemma:doublereverse» G D G E h137).1
          have h235 : EE E B D B := («lemma:doublereverse» B D B E (by bk)).1
          have h237 : RR E G B := ⟨D, (show BE E G D by bk), h234, h235, (show NE G B by bk)⟩
          have h238 : RR B G E := «lemma:8.2» E G B h237
          have h240 : CO F B G := by have hr := (show CO A B G by bk); subst h195; exact hr
          have h242 : G = F := «lemma:droppedperpendicularunique» B G E F h238 h201 (by bk)
          exact (show F = G by bk)
        · have h248 : EE E F C F := («lemma:doublereverse» F E F C (by bk)).2
          have h250 : RR E F A := ⟨C, (show BE E F C by bk), h248, (show EE E A C A by bk), (show NE F A by bk)⟩
          have h251 : RR A F E := «lemma:8.2» E F A h250
          have h253 : EE E G D G := («lemma:doublereverse» G D G E h137).1
          have h256 : RR E G A := ⟨D, (show BE E G D by bk), h253, (show EE E A D A by bk), (show NE G A by bk)⟩
          have h257 : RR A G E := «lemma:8.2» E G A h256
          have h263 : CO A F G := «lemma:collinear4» B A F G (by bk) (by bk) (by bk)
          have h264 : F = G := «lemma:droppedperpendicularunique» A F E G h251 h257 h263
          exact h264
      exact h266
  have h270 : EE A F A G := by have hr := (show EE A G A G by bk); subst h268; exact hr
  have h275 : EE F B G B := by have hr := (show EE G B G B by bk); subst h268; exact hr
  have h279 : EE F C G D := «lemma:fiveline» A F B A G B C D (by bk) (by bk) h275 (by bk) (by bk) (by bk) (by bk)
  have h280 : EE F C F D := by subst h268; exact h279
  have h283 : BE E F D := by have hr := (show BE E G D by bk); subst h268; exact hr
  have h284 : RA F D C := ⟨E, (show BE E F C by bk), h283⟩
  have h290 : NE F D := by
    intro h286
    have h288 : CO A B D := by have hr := (show CO A B F by bk); subst h286; exact hr
    exact nc_co_false (show NC A B D by bk) h288
  have h291 : RA F D D := «lemma:ray4» F D D (Or.inr (Or.inl (show D = D by bk))) h290
  have h292 : C = D := «lemma:layoffunique» F D C D h284 h291 h280
  exact h292

end Euclid
