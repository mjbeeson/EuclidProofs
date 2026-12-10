import EuclidLean.Basic
import EuclidLean.L_3_5b
import EuclidLean.L_8_2
import EuclidLean.L_Euclid4
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_angleordertransitive
import EuclidLean.L_anglesofrightareacute
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_droppedperpendicularunique
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_lessthanadditive
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_lessthantransitive
import EuclidLean.L_radiiequal
import EuclidLean.L_ray1
import EuclidLean.L_ray4
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.L_rightangleNC
import EuclidLean.L_trichotomy2
import EuclidLean.Prop04
import EuclidLean.Prop10
import EuclidLean.Prop16
import EuclidLean.Prop19

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.15B» (J E P Q A B F G : 𝕄) (h1 : CI J E P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON F J) (h5 : ON G J) (h6 : NE A B) (h7 : NE F G) (h8 : CL A B F G E) :
    LT F G A B := by
  obtain ⟨X, Y, h9⟩ := id h8
  have h10 : PA E X A B X := h9.1
  have h11 : PA E Y F G Y := h9.2.1
  have h12 : LT E X E Y := h9.2.2
  obtain ⟨U, h13⟩ := id h10
  have h14 : CO A B X := h13.2.1
  have h15 : CO A B U := h13.2.2.1
  have h16 : RR U X E := h13.2.2.2
  obtain ⟨V, h17⟩ := id h11
  have h18 : CO F G Y := h17.2.1
  have h19 : CO F G V := h17.2.2.1
  have h20 : RR V Y E := h17.2.2.2
  have h21 : EE E A E B := «lemma:radiiequal» J E P Q A B h1 h2 h3
  have h22 : EE E F E G := «lemma:radiiequal» J E P Q F G h1 h4 h5
  have h23 : EE E A E F := «lemma:radiiequal» J E P Q A F h1 h2 h4
  obtain ⟨M, h24⟩ := «proposition:10» A B h6
  have h25 : BE A M B := h24.1
  have h26 : EE M A M B := h24.2
  have h27 : NC U X E := «lemma:rightangleNC» U X E h16
  have h28 : CO A B M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h25)))))
  have h34 : NE M E := by
    intro h29
    have h30 : E = M := «lemma:equalitysymmetric» M E h29
    have h31 : CO A B E := by subst h29; exact h28
    have h32 : CO U X E := «lemma:collinear5» A B U X E h6 h15 h14 h31
    have h33 : NC U X E := h27
    exact nc_co_false h33 h32
  have h35 : EE A M B M := («lemma:congruenceflip» M A M B h26).1
  have h36 : EE A E B E := («lemma:congruenceflip» E A E B h21).1
  have h37 : RR A M E := ⟨B, h25, h35, h36, h34⟩
  have h38 : CO B U X := «lemma:collinear4» A B U X h15 h14 h6
  have h39 : CO U X B := («lemma:collinearorder» B U X h38).2.1
  have h40 : CO B A U := («lemma:collinearorder» A B U h15).1
  have h41 : CO B A X := («lemma:collinearorder» A B X h14).1
  have h42 : NE B A := «lemma:inequalitysymmetric» A B h6
  have h43 : CO A U X := «lemma:collinear4» B A U X h40 h41 h42
  have h44 : CO U X A := («lemma:collinearorder» A U X h43).2.1
  have h45 : CO B A M := («lemma:collinearorder» A B M h28).1
  have h46 : CO A M X := «lemma:collinear4» B A M X h45 h41 h42
  have h47 : CO B M X := «lemma:collinear4» A B M X h28 h14 h6
  have h48 : CO A M B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25))))
  have h49 : NE M B := («lemma:betweennotequal» A M B h25).1
  have h50 : NE B M := «lemma:inequalitysymmetric» M B h49
  have h64 : M = X := by
    have hor : (A = X) ∨ (NE A X) := Classical.byCases (fun h : A = X => Or.inl h) (fun h => Or.inr h)
    rcases hor with h52 | h60
    · have h53 : X = A := «lemma:equalitysymmetric» A X h52
      have h54 : NE X B := by subst h52; exact h6
      have h55 : NE B X := «lemma:inequalitysymmetric» X B h54
      have h56 : RR B X E := «lemma:collinearright» U X E B h16 h39 h55
      have h57 : RR B M E := «lemma:collinearright» A M E B h37 h48 h50
      have h58 : M = X := «lemma:droppedperpendicularunique» B M E X h57 h56 h47
      exact h58
    · have h61 : RR A X E := «lemma:collinearright» U X E A h16 h44 h60
      have h62 : M = X := «lemma:droppedperpendicularunique» A M E X h37 h61 h46
      exact h62
  have h65 : X = M := «lemma:equalitysymmetric» M X h64
  have h66 : BE A X B := by subst h64; exact h25
  have h67 : EE X A X B := by subst h64; exact h26
  have h68 : RR A X E := by subst h64; exact h37
  obtain ⟨N, h69⟩ := «proposition:10» F G h7
  have h70 : BE F N G := h69.1
  have h71 : EE N F N G := h69.2
  have h72 : NC V Y E := «lemma:rightangleNC» V Y E h20
  have h73 : CO F G N := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h70)))))
  have h79 : NE N E := by
    intro h74
    have h75 : E = N := «lemma:equalitysymmetric» N E h74
    have h76 : CO F G E := by subst h74; exact h73
    have h77 : CO V Y E := «lemma:collinear5» F G V Y E h7 h19 h18 h76
    have h78 : NC V Y E := h72
    exact nc_co_false h78 h77
  have h80 : EE F N G N := («lemma:congruenceflip» N F N G h71).1
  have h81 : EE F E G E := («lemma:congruenceflip» E F E G h22).1
  have h82 : RR F N E := ⟨G, h70, h80, h81, h79⟩
  have h83 : CO G V Y := «lemma:collinear4» F G V Y h19 h18 h7
  have h84 : CO V Y G := («lemma:collinearorder» G V Y h83).2.1
  have h85 : CO G F V := («lemma:collinearorder» F G V h19).1
  have h86 : CO G F Y := («lemma:collinearorder» F G Y h18).1
  have h87 : NE G F := «lemma:inequalitysymmetric» F G h7
  have h88 : CO F V Y := «lemma:collinear4» G F V Y h85 h86 h87
  have h89 : CO V Y F := («lemma:collinearorder» F V Y h88).2.1
  have h90 : CO G F N := («lemma:collinearorder» F G N h73).1
  have h91 : CO F N Y := «lemma:collinear4» G F N Y h90 h86 h87
  have h92 : CO G N Y := «lemma:collinear4» F G N Y h73 h18 h7
  have h93 : CO F N G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h70))))
  have h94 : NE N G := («lemma:betweennotequal» F N G h70).1
  have h95 : NE G N := «lemma:inequalitysymmetric» N G h94
  have h109 : N = Y := by
    have hor : (F = Y) ∨ (NE F Y) := Classical.byCases (fun h : F = Y => Or.inl h) (fun h => Or.inr h)
    rcases hor with h97 | h105
    · have h98 : Y = F := «lemma:equalitysymmetric» F Y h97
      have h99 : NE Y G := by subst h97; exact h7
      have h100 : NE G Y := «lemma:inequalitysymmetric» Y G h99
      have h101 : RR G Y E := «lemma:collinearright» V Y E G h20 h84 h100
      have h102 : RR G N E := «lemma:collinearright» F N E G h82 h93 h95
      have h103 : N = Y := «lemma:droppedperpendicularunique» G N E Y h102 h101 h92
      exact h103
    · have h106 : RR F Y E := «lemma:collinearright» V Y E F h20 h89 h105
      have h107 : N = Y := «lemma:droppedperpendicularunique» F N E Y h82 h106 h91
      exact h107
  have h110 : Y = N := «lemma:equalitysymmetric» N Y h109
  have h111 : BE F Y G := by subst h109; exact h70
  have h112 : EE Y F Y G := by subst h109; exact h71
  have h113 : RR F Y E := by subst h109; exact h82
  obtain ⟨Z, h114⟩ := id h12
  have h115 : BE E Z Y := h114.1
  have h116 : EE E Z E X := h114.2
  have h117 : NE A X := («lemma:betweennotequal» A X B h66).2.1
  have h118 : NE X A := «lemma:inequalitysymmetric» A X h117
  have h119 : NE F Y := («lemma:betweennotequal» F Y G h111).2.1
  have h120 : NE Y F := «lemma:inequalitysymmetric» F Y h119
  obtain ⟨W, h121⟩ := «lemma:layoff» X A Y F h118 h120
  have h122 : RA X A W := h121.1
  have h123 : EE X W Y F := h121.2
  have h124 : NE X W := «lemma:raystrict» X A W h122
  have h125 : NE W X := «lemma:inequalitysymmetric» X W h124
  have h126 : CO X A W := «lemma:rayimpliescollinear» X A W h122
  have h127 : CO A X W := («lemma:collinearorder» X A W h126).1
  have h128 : RR W X E := «lemma:collinearright» A X E W h68 h127 h125
  have h129 : NC A X E := «lemma:rightangleNC» A X E h68
  have h130 : NE X E := («lemma:NCdistinct» A X E h129).2.1
  have h131 : NE Z Y := («lemma:betweennotequal» E Z Y h115).1
  obtain ⟨K, h132⟩ := «lemma:extension» X E Z Y h130 h131
  have h133 : BE X E K := h132.1
  have h134 : EE E K Z Y := h132.2
  have h135 : EE E X E Z := «lemma:congruencesymmetric» E Z E X h116
  have h136 : EE X E E Z := («lemma:congruenceflip» E X E Z h135).2.1
  have h137 : EE X K E Y := «cn:sumofparts» X E E Z K Y h136 h134 h133 h115
  have h138 : RR E X W := «lemma:8.2» W X E h128
  have h139 : CO X E K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h133))))
  have h140 : CO E X K := («lemma:collinearorder» X E K h139).1
  have h141 : NE X K := («lemma:betweennotequal» X E K h133).2.2
  have h142 : NE K X := «lemma:inequalitysymmetric» X K h141
  have h143 : RR K X W := «lemma:collinearright» E X W K h138 h140 h142
  have h144 : RR W X K := «lemma:8.2» K X W h143
  have h145 : EA W X K F Y E := «lemma:Euclid4» W X K F Y E h144 h113
  have h146 : EE X K Y E := («lemma:congruenceflip» X K E Y h137).2.2
  have h147 : EE W K F E := («proposition:04» X W Y F K E h123 h146 h145).1
  have h148 : NC W X E := «lemma:rightangleNC» W X E h128
  have h149 : TR W X E := h148
  have h150 : AO E X W W E K := («proposition:16» W X E K h149 h133).2
  have h151 : AC X K W := («lemma:anglesofrightareacute» K X W h143).1
  obtain ⟨R, S, T, h152⟩ := id h151
  have h153 : RR R S T := h152.1
  have h154 : AO X K W R S T := h152.2
  have h155 : NC K X W := «lemma:rightangleNC» K X W h143
  have h156 : NC X K W := («lemma:NCorder» K X W h155).1
  have h157 : EA X K W X K W := «lemma:equalanglesreflexive» X K W h156
  have h158 : BE K E X := «axiom:betweennesssymmetry» X E K h133
  have h159 : (BE K E X) ∨ (E = X) ∨ (BE K X E) := Or.inl h158
  have h160 : RA K X E := «lemma:ray4» K E X (Or.inl h158) h142
  have h161 : W = W := «cn:equalityreflexive» W
  have h162 : (BE K W W) ∨ (W = W) ∨ (BE K W W) := Or.inr (Or.inl h161)
  have h163 : NE K W := («lemma:NCdistinct» X K W h156).2.1
  have h164 : RA K W W := «lemma:ray4» K W W (Or.inr (Or.inl h161)) h163
  have h165 : EA X K W E K W := «lemma:equalangleshelper» X K W X K W E W h157 h160 h164
  have h166 : EA E K W X K W := «lemma:equalanglessymmetric» X K W E K W h165
  have h167 : AO E K W R S T := «lemma:angleorderrespectscongruence2» X K W R S T E K W h154 h166
  have h168 : EA E X W R S T := «lemma:Euclid4» E X W R S T h138 h153
  have h169 : AO E K W E X W := «lemma:angleorderrespectscongruence» E K W R S T E X W h167 h168
  have h170 : AO E K W W E K := «lemma:angleordertransitive» E K W E X W W E K h169 h150
  have h171 : NC X E W := («lemma:NCorder» W X E h148).2.1
  have h172 : E = E := «cn:equalityreflexive» E
  have h173 : CO X E E := Or.inr (Or.inr (Or.inl h172))
  have h174 : NE E K := («lemma:betweennotequal» X E K h133).1
  have h175 : NC E K W := «lemma:NChelper» X E W E K h171 h173 h139 h174
  have h176 : NC W E K := («lemma:NCorder» E K W h175).2.2.1
  have h177 : TR W E K := h176
  have h178 : LT W E W K := «proposition:19» W E K h177 h170
  have h179 : LT W E F E := «lemma:lessthancongruence» W E W K F E h178 h147
  have h180 : EE A E F E := («lemma:congruenceflip» E A E F h23).1
  have h181 : EE F E A E := «lemma:congruencesymmetric» A E F E h180
  have h182 : EE F E E A := («lemma:congruenceflip» F E A E h181).2.2
  have h183 : (BE X W A) ∨ (A = W) ∨ (BE X A W) := «lemma:ray1» X A W h122
  have h234 : BE X W A := by
    rcases h183 with h185 | h187 | h195
    · exact h185
    · have h193 : BE X W A := by
        have hf : (¬(BE X W A)) → False := by
          intro h188
          have h189 : W = A := «lemma:equalitysymmetric» A W h187
          have h190 : EE W E F E := by subst h187; exact h180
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
          have h203 : RR r s t := h202.1
          have h204 : AO X W E r s t := h202.2
          have h205 : NC X W E := («lemma:NCorder» W X E h148).1
          have h206 : EA X W E X W E := «lemma:equalanglesreflexive» X W E h205
          have h207 : BE W A X := «axiom:betweennesssymmetry» X A W h195
          have h208 : (BE W A X) ∨ (A = X) ∨ (BE W X A) := Or.inl h207
          have h209 : RA W X A := «lemma:ray4» W A X (Or.inl h207) h125
          have h210 : (BE W E E) ∨ (E = E) ∨ (BE W E E) := Or.inr (Or.inl h172)
          have h211 : NE W E := («lemma:NCdistinct» W E K h176).1
          have h212 : RA W E E := «lemma:ray4» W E E (Or.inr (Or.inl h172)) h211
          have h213 : EA X W E A W E := «lemma:equalangleshelper» X W E X W E A E h206 h209 h212
          have h214 : EA A W E X W E := «lemma:equalanglessymmetric» X W E A W E h213
          have h215 : AO A W E r s t := «lemma:angleorderrespectscongruence2» X W E r s t A W E h204 h214
          have h216 : EA A X E r s t := «lemma:Euclid4» A X E r s t h68 h203
          have h217 : AO A W E A X E := «lemma:angleorderrespectscongruence» A W E r s t A X E h215 h216
          have h218 : AO A W E E A W := «lemma:angleordertransitive» A W E A X E E A W h217 h200
          have h219 : NC X A E := («lemma:NCorder» A X E h129).1
          have h220 : A = A := «cn:equalityreflexive» A
          have h221 : CO X A A := Or.inr (Or.inr (Or.inl h220))
          have h222 : NE A W := («lemma:betweennotequal» X A W h195).1
          have h223 : NC A W E := «lemma:NChelper» X A E A W h219 h221 h126 h222
          have h224 : NC E A W := («lemma:NCorder» A W E h223).2.2.1
          have h225 : TR E A W := h224
          have h226 : LT E A E W := «proposition:19» E A W h225 h218
          have h227 : EE E W W E := «cn:equalityreverse» E W
          have h228 : LT E A W E := «lemma:lessthancongruence» E A E W W E h226 h227
          have h229 : LT E A F E := «lemma:lessthantransitive» E A W E F E h228 h179
          have h230 : LT E A E A := «lemma:lessthancongruence» E A F E E A h229 h182
          have h231 : ¬(LT E A E A) := «lemma:trichotomy2» E A E A h230
          exact h231 h230
        exact Classical.byContradiction hf
      exact h232
  have h235 : LT Y F X A := ⟨W, h234, h123⟩
  have h236 : EE Y F F Y := «cn:equalityreverse» Y F
  have h237 : LT F Y X A := «lemma:lessthancongruence2» Y F X A F Y h235 h236
  have h238 : EE X A A X := «cn:equalityreverse» X A
  have h239 : LT F Y A X := «lemma:lessthancongruence» F Y X A A X h237 h238
  have h240 : LT Y G X A := «lemma:lessthancongruence2» Y F X A Y G h235 h112
  have h241 : LT Y G X B := «lemma:lessthancongruence» Y G X A X B h240 h67
  obtain ⟨H, h242⟩ := id h241
  have h243 : BE X H B := h242.1
  have h244 : EE X H Y G := h242.2
  have h245 : BE A X H := «axiom:innertransitivity» A X B H h66 h243
  have h246 : EE Y G X H := «lemma:congruencesymmetric» X H Y G h244
  have h247 : LT F G A H := «lemma:lessthanadditive» F Y A X G H h239 h111 h245 h246
  have h248 : BE A H B := «lemma:3.5b» A X B H h66 h243
  have h249 : EE A H A H := «cn:congruencereflexive» A H
  have h250 : LT A H A B := ⟨H, h248, h249⟩
  have h251 : LT F G A B := «lemma:lessthantransitive» F G A H A B h247 h250
  exact h251

end Euclid
