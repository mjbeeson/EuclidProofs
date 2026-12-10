import EuclidAuto.Basic
import EuclidAuto.L_3_5b
import EuclidAuto.L_8_2
import EuclidAuto.L_Euclid4
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_angleordertransitive
import EuclidAuto.L_anglesofrightareacute
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearright
import EuclidAuto.L_droppedperpendicularunique
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_extension
import EuclidAuto.L_layoff
import EuclidAuto.L_lessthanadditive
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_radiiequal
import EuclidAuto.L_ray1
import EuclidAuto.L_ray4
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_trichotomy2
import EuclidAuto.Prop04
import EuclidAuto.Prop10
import EuclidAuto.Prop16
import EuclidAuto.Prop19
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.15B» (J E P Q A B F G : 𝕄) (h1 : CI J E P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON F J) (h5 : ON G J) (h6 : NE A B) (h7 : NE F G) (h8 : CL A B F G E) :
    LT F G A B := by
  obtain ⟨X, Y, h9⟩ := id h8
  obtain ⟨U, h13⟩ := (show PA E X A B X by bk)
  obtain ⟨V, h17⟩ := (show PA E Y F G Y by bk)
  have h21 : EE E A E B := «lemma:radiiequal» J E P Q A B h1 h2 h3
  have h22 : EE E F E G := «lemma:radiiequal» J E P Q F G h1 h4 h5
  have h23 : EE E A E F := «lemma:radiiequal» J E P Q A F h1 h2 h4
  obtain ⟨M, h24⟩ := «proposition:10» A B h6
  have h27 : NC U X E := «lemma:rightangleNC» U X E (by bk)
  have h28 : CO A B M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE A M B by bk))))))
  have h34 : NE M E := by
    intro h29
    have h31 : CO A B E := by subst h29; exact h28
    have h32 : CO U X E := «lemma:collinear5» A B U X E h6 (by bk) (by bk) h31
    exact nc_co_false (show NC U X E by bk) h32
  have h37 : RR A M E := ⟨B, (show BE A M B by bk), (show EE A M B M by bk), (show EE A E B E by bk), h34⟩
  have h38 : CO B U X := «lemma:collinear4» A B U X (by bk) (by bk) h6
  have h43 : CO A U X := «lemma:collinear4» B A U X (by bk) (by bk) (by bk)
  have h46 : CO A M X := «lemma:collinear4» B A M X (by bk) (by bk) (by bk)
  have h47 : CO B M X := «lemma:collinear4» A B M X h28 (by bk) h6
  have h48 : CO A M B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A M B by bk)))))
  have h64 : M = X := by
    have hor : (A = X) ∨ (NE A X) := Classical.byCases (fun h : A = X => Or.inl h) (fun h => Or.inr h)
    rcases hor with h52 | h60
    · have h54 : NE X B := by subst h52; exact h6
      have h56 : RR B X E := «lemma:collinearright» U X E B (by bk) (by bk) (by bk)
      have h57 : RR B M E := «lemma:collinearright» A M E B h37 h48 (by bk)
      have h58 : M = X := «lemma:droppedperpendicularunique» B M E X h57 h56 h47
      exact h58
    · have h61 : RR A X E := «lemma:collinearright» U X E A (by bk) (by bk) h60
      have h62 : M = X := «lemma:droppedperpendicularunique» A M E X h37 h61 h46
      exact h62
  have h66 : BE A X B := by have hr := (show BE A M B by bk); subst h64; exact hr
  have h67 : EE X A X B := by have hr := (show EE M A M B by bk); subst h64; exact hr
  have h68 : RR A X E := by subst h64; exact h37
  obtain ⟨N, h69⟩ := «proposition:10» F G h7
  have h72 : NC V Y E := «lemma:rightangleNC» V Y E (by bk)
  have h73 : CO F G N := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE F N G by bk))))))
  have h79 : NE N E := by
    intro h74
    have h76 : CO F G E := by subst h74; exact h73
    have h77 : CO V Y E := «lemma:collinear5» F G V Y E h7 (by bk) (by bk) h76
    exact nc_co_false (show NC V Y E by bk) h77
  have h82 : RR F N E := ⟨G, (show BE F N G by bk), (show EE F N G N by bk), (show EE F E G E by bk), h79⟩
  have h83 : CO G V Y := «lemma:collinear4» F G V Y (by bk) (by bk) h7
  have h88 : CO F V Y := «lemma:collinear4» G F V Y (by bk) (by bk) (by bk)
  have h91 : CO F N Y := «lemma:collinear4» G F N Y (by bk) (by bk) (by bk)
  have h92 : CO G N Y := «lemma:collinear4» F G N Y h73 (by bk) h7
  have h93 : CO F N G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F N G by bk)))))
  have h109 : N = Y := by
    have hor : (F = Y) ∨ (NE F Y) := Classical.byCases (fun h : F = Y => Or.inl h) (fun h => Or.inr h)
    rcases hor with h97 | h105
    · have h99 : NE Y G := by subst h97; exact h7
      have h101 : RR G Y E := «lemma:collinearright» V Y E G (by bk) (by bk) (by bk)
      have h102 : RR G N E := «lemma:collinearright» F N E G h82 h93 (by bk)
      have h103 : N = Y := «lemma:droppedperpendicularunique» G N E Y h102 h101 h92
      exact h103
    · have h106 : RR F Y E := «lemma:collinearright» V Y E F (by bk) (by bk) h105
      have h107 : N = Y := «lemma:droppedperpendicularunique» F N E Y h82 h106 h91
      exact h107
  have h111 : BE F Y G := by have hr := (show BE F N G by bk); subst h109; exact hr
  have h112 : EE Y F Y G := by have hr := (show EE N F N G by bk); subst h109; exact hr
  have h113 : RR F Y E := by subst h109; exact h82
  obtain ⟨Z, h114⟩ := (show LT E X E Y by bk)
  obtain ⟨W, h121⟩ := «lemma:layoff» X A Y F (by bk) (by bk)
  have h124 : NE X W := «lemma:raystrict» X A W (by bk)
  have h126 : CO X A W := «lemma:rayimpliescollinear» X A W (by bk)
  have h128 : RR W X E := «lemma:collinearright» A X E W h68 (by bk) (by bk)
  have h129 : NC A X E := «lemma:rightangleNC» A X E h68
  obtain ⟨K, h132⟩ := «lemma:extension» X E Z Y (by bk) (by bk)
  have h137 : EE X K E Y := «cn:sumofparts» X E E Z K Y (by bk) (by bk) (by bk) (by bk)
  have h138 : RR E X W := «lemma:8.2» W X E h128
  have h139 : CO X E K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE X E K by bk)))))
  have h143 : RR K X W := «lemma:collinearright» E X W K h138 (by bk) (by bk)
  have h144 : RR W X K := «lemma:8.2» K X W h143
  have h145 : EA W X K F Y E := «lemma:Euclid4» W X K F Y E h144 h113
  have h147 : EE W K F E := («proposition:04» X W Y F K E (by bk) (by bk) h145).1
  have h148 : NC W X E := «lemma:rightangleNC» W X E h128
  have h149 : TR W X E := h148
  have h150 : AO E X W W E K := («proposition:16» W X E K h149 (by bk)).2
  have h151 : AC X K W := («lemma:anglesofrightareacute» K X W h143).1
  obtain ⟨R, S, T, h152⟩ := id h151
  have h155 : NC K X W := «lemma:rightangleNC» K X W h143
  have h160 : RA K X E := «lemma:ray4» K E X (Or.inl (show BE K E X by bk)) (by bk)
  have h164 : RA K W W := «lemma:ray4» K W W (Or.inr (Or.inl (show W = W by bk))) (by bk)
  have h165 : EA X K W E K W := «lemma:equalangleshelper» X K W X K W E W (by bk) h160 h164
  have h167 : AO E K W R S T := «lemma:angleorderrespectscongruence2» X K W R S T E K W (by bk) (by bk)
  have h168 : EA E X W R S T := «lemma:Euclid4» E X W R S T h138 (by bk)
  have h169 : AO E K W E X W := «lemma:angleorderrespectscongruence» E K W R S T E X W h167 h168
  have h170 : AO E K W W E K := «lemma:angleordertransitive» E K W E X W W E K h169 h150
  have h173 : CO X E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h175 : NC E K W := «lemma:NChelper» X E W E K (by bk) h173 h139 (by bk)
  have h177 : TR W E K := (show NC W E K by bk)
  have h178 : LT W E W K := «proposition:19» W E K h177 h170
  have h179 : LT W E F E := «lemma:lessthancongruence» W E W K F E h178 h147
  have h183 : (BE X W A) ∨ (A = W) ∨ (BE X A W) := «lemma:ray1» X A W (by bk)
  have h234 : BE X W A := by
    rcases h183 with h185 | h187 | h195
    · exact h185
    · have h193 : BE X W A := by
        have hf : (¬(BE X W A)) → False := by
          intro h188
          have h190 : EE W E F E := by have hr := (show EE A E F E by bk); subst h187; exact hr
          have h191 : LT F E F E := «lemma:lessthancongruence2» W E F E F E h179 h190
          have h192 : ¬(LT F E F E) := «lemma:trichotomy2» F E F E h191
          exact h192 h191
        exact Classical.byContradiction hf
      exact h193
    · have h232 : BE X W A := by
        have hf : (¬(BE X W A)) → False := by
          intro h196
          have h197 : RR E X A := «lemma:8.2» A X E h68
          have h198 : NC E X A := «lemma:rightangleNC» E X A h197
          have h199 : TR E X A := h198
          have h200 : AO A X E E A W := («proposition:16» E X A W h199 h195).2
          have h201 : AC X W E := («lemma:anglesofrightareacute» W X E h128).1
          obtain ⟨r, s, t, h202⟩ := id h201
          have h209 : RA W X A := «lemma:ray4» W A X (Or.inl (show BE W A X by bk)) (by bk)
          have h212 : RA W E E := «lemma:ray4» W E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
          have h213 : EA X W E A W E := «lemma:equalangleshelper» X W E X W E A E (by bk) h209 h212
          have h215 : AO A W E r s t := «lemma:angleorderrespectscongruence2» X W E r s t A W E (by bk) (by bk)
          have h216 : EA A X E r s t := «lemma:Euclid4» A X E r s t h68 (by bk)
          have h217 : AO A W E A X E := «lemma:angleorderrespectscongruence» A W E r s t A X E h215 h216
          have h218 : AO A W E E A W := «lemma:angleordertransitive» A W E A X E E A W h217 h200
          have h221 : CO X A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
          have h223 : NC A W E := «lemma:NChelper» X A E A W (by bk) h221 h126 (by bk)
          have h225 : TR E A W := (show NC E A W by bk)
          have h226 : LT E A E W := «proposition:19» E A W h225 h218
          have h227 : EE E W W E := «cn:equalityreverse» E W
          have h228 : LT E A W E := «lemma:lessthancongruence» E A E W W E h226 h227
          have h229 : LT E A F E := «lemma:lessthantransitive» E A W E F E h228 h179
          have h230 : LT E A E A := «lemma:lessthancongruence» E A F E E A h229 (by bk)
          have h231 : ¬(LT E A E A) := «lemma:trichotomy2» E A E A h230
          exact h231 h230
        exact Classical.byContradiction hf
      exact h232
  have h235 : LT Y F X A := ⟨W, h234, (show EE X W Y F by bk)⟩
  have h236 : EE Y F F Y := «cn:equalityreverse» Y F
  have h237 : LT F Y X A := «lemma:lessthancongruence2» Y F X A F Y h235 h236
  have h238 : EE X A A X := «cn:equalityreverse» X A
  have h239 : LT F Y A X := «lemma:lessthancongruence» F Y X A A X h237 h238
  have h240 : LT Y G X A := «lemma:lessthancongruence2» Y F X A Y G h235 h112
  have h241 : LT Y G X B := «lemma:lessthancongruence» Y G X A X B h240 h67
  obtain ⟨H, h242⟩ := id h241
  have h245 : BE A X H := «axiom:innertransitivity» A X B H h66 (by bk)
  have h247 : LT F G A H := «lemma:lessthanadditive» F Y A X G H h239 h111 h245 (by bk)
  have h248 : BE A H B := «lemma:3.5b» A X B H h66 (by bk)
  have h250 : LT A H A B := ⟨H, h248, (show EE A H A H by bk)⟩
  have h251 : LT F G A B := «lemma:lessthantransitive» F G A H A B h247 h250
  exact h251

end Euclid
