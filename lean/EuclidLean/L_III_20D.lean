import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_III_02converse
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition2
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_insidecircle
import EuclidLean.L_insidecrossbar
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthantransitive
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_radiiequal
import EuclidLean.L_ray4
import EuclidLean.L_samenotopposite
import EuclidLean.L_sameside2
import EuclidLean.L_samesideflip
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_samesidetransitive
import EuclidLean.L_sumofequalsisdouble
import EuclidLean.L_trichotomy2
import EuclidLean.L_twosides
import EuclidLean.Prop05
import EuclidLean.Prop10
import EuclidLean.Prop32
import EuclidLean.PropIII_02
import EuclidLean.PropIII_20
import EuclidLean.PropIII_20A

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.20D» (J F P Q A B D : 𝕄) (h1 : CI J F P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON D J) (h5 : SS F A B D) :
    DA B F D B A D := by
  obtain ⟨x, u, v, h6⟩ := id h5
  have h7 : NC B D F := h6.2.2.2.2.1
  have h8 : NC B D A := h6.2.2.2.2.2
  have h9 : NC A B D := («lemma:NCorder» B D A h8).2.2.1
  have h10 : NC A D B := («lemma:NCorder» A B D h9).2.2.2.1
  have h11 : NC D B A := («lemma:NCorder» B D A h8).1
  have h12 : NC D B F := («lemma:NCorder» B D F h7).1
  have h13 : SS F A D B := «lemma:samesideflip» F A B D h5
  have h14 : NE A B := («lemma:NCdistinct» A B D h9).1
  have h15 : NE A D := («lemma:NCdistinct» A D B h10).1
  have h16 : NE B D := («lemma:NCdistinct» B D A h8).1
  have h17 : NE D B := «lemma:inequalitysymmetric» B D h16
  have h18 : NE B A := «lemma:inequalitysymmetric» A B h14
  have h19 : NE D A := «lemma:inequalitysymmetric» A D h15
  have h20 : EE F A F B := «lemma:radiiequal» J F P Q A B h1 h2 h3
  have h21 : EE F A F D := «lemma:radiiequal» J F P Q A D h1 h2 h4
  have h22 : NE F A := «lemma:centernotoncircle» J F P Q A h1 h2
  have h23 : NE F B := «lemma:centernotoncircle» J F P Q B h1 h3
  have h24 : NE F D := «lemma:centernotoncircle» J F P Q D h1 h4
  have h25 : NE A F := «lemma:inequalitysymmetric» F A h22
  have h26 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 h2
  have h27 : EE F B P Q := «axiom:circle-center-radius» J F P Q B h1 h3
  have h28 : EE F D P Q := «axiom:circle-center-radius» J F P Q D h1 h4
  have h29 : NE P Q := «axiom:nocollapse» F D P Q h24 h28
  have h30 : F = F := «cn:equalityreflexive» F
  have h31 : (F = F) ∨ (LT F F P Q) := Or.inl h30
  have h32 : IC F J := ⟨F, P, Q, h1, Or.inl h30⟩
  have h33 : A = A := «cn:equalityreflexive» A
  have h34 : B = B := «cn:equalityreflexive» B
  have h35 : D = D := «cn:equalityreflexive» D
  have h416 : DA B F D B A D := by
    have hor : (CO A B F) ∨ (¬(CO A B F)) := Classical.byCases (fun h : CO A B F => Or.inl h) (fun h => Or.inr h)
    rcases hor with h37 | h74
    · have h38 : BE A F B := «lemma:III.02converse» J F P Q A B F h1 h29 h2 h3 h14 h37 h32
      have h39 : A = A := «cn:equalityreflexive» A
      have h40 : CO A B A := Or.inr (Or.inl h39)
      have h41 : NC A F D := «lemma:NChelper» A B D A F h9 h40 h37 h25
      have h42 : NC D A F := («lemma:NCorder» A F D h41).2.2.1
      have h43 : NC F A D := («lemma:NCorder» A F D h41).1
      have h44 : TR D A F := h42
      have h45 : AS F D A D A F D F B := «proposition:32» D A F B h44 h38
      have h46 : TR F A D := h43
      have h47 : IS F A D := ⟨h46, h21⟩
      have h48 : EA F A D F D A := «proposition:05» F A D h47
      have h49 : EA F D A F A D := «lemma:equalanglessymmetric» F A D F D A h48
      have h50 : EA F A D D A F := «lemma:ABCequalsCBA» F A D h43
      have h51 : EA F D A D A F := «lemma:equalanglestransitive» F D A F A D D A F h49 h50
      have h52 : CO A F F := Or.inr (Or.inr (Or.inl h30))
      have h53 : CO A F B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h38))))
      have h54 : NE F B := («lemma:betweennotequal» A F B h38).1
      have h55 : NC F B D := «lemma:NChelper» A F D F B h41 h52 h53 h54
      have h56 : NC D F B := («lemma:NCorder» B D F h7).2.1
      have h57 : EA D F B B F D := «lemma:ABCequalsCBA» D F B h56
      have h58 : AS F D A D A F B F D := «lemma:angleaddition2» F D A D A F D F B B F D h45 h57
      have h59 : DA B F D F D A := «lemma:sumofequalsisdouble» F D A D A F B F D h51 h58
      obtain ⟨G, h60⟩ := id h59
      have h61 : EA B F G G F D := h60.1
      have h62 : BE B G D := h60.2.1
      have h63 : EA B F G F D A := h60.2.2
      have h64 : EA F A D F A D := «lemma:equalanglesreflexive» F A D h43
      have h65 : (BE A B F) ∨ (B = F) ∨ (BE A F B) := Or.inr (Or.inr (h38))
      have h66 : RA A F B := «lemma:ray4» A B F (Or.inr (Or.inr (h38))) h25
      have h67 : (BE A D D) ∨ (D = D) ∨ (BE A D D) := Or.inr (Or.inl h35)
      have h68 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl h35)) h15
      have h69 : EA F A D B A D := «lemma:equalangleshelper» F A D F A D B D h64 h66 h68
      have h70 : EA F D A B A D := «lemma:equalanglestransitive» F D A F A D B A D h49 h69
      have h71 : EA B F G B A D := «lemma:equalanglestransitive» B F G F D A B A D h63 h70
      have h72 : DA B F D B A D := ⟨G, h61, h62, h71⟩
      exact h72
    · have h77 : NC A B F := by
        have hf : (CO A B F) → False := by
          intro h75
          have h76 : ¬(CO A B F) := h74
          exact h76 h75
        exact nc_of_not_co hf
      have h414 : DA B F D B A D := by
        have hor : (CO A D F) ∨ (¬(CO A D F)) := Classical.byCases (fun h : CO A D F => Or.inl h) (fun h => Or.inr h)
        rcases hor with h79 | h108
        · have h80 : BE A F D := «lemma:III.02converse» J F P Q A D F h1 h29 h2 h4 h15 h79 h32
          have h81 : CO A D A := Or.inr (Or.inl h33)
          have h82 : NC A F B := «lemma:NChelper» A D B A F h10 h81 h79 h25
          have h83 : NC B A F := («lemma:NCorder» A B F h77).1
          have h84 : NC F A B := («lemma:NCorder» A F B h82).1
          have h85 : TR B A F := h83
          have h86 : AS F B A B A F B F D := «proposition:32» B A F D h85 h80
          have h87 : TR F A B := h84
          have h88 : IS F A B := ⟨h87, h20⟩
          have h89 : EA F A B F B A := «proposition:05» F A B h88
          have h90 : EA F B A F A B := «lemma:equalanglessymmetric» F A B F B A h89
          have h91 : EA F A B B A F := «lemma:ABCequalsCBA» F A B h84
          have h92 : EA F B A B A F := «lemma:equalanglestransitive» F B A F A B B A F h90 h91
          have h93 : DA B F D F B A := «lemma:sumofequalsisdouble» F B A B A F B F D h92 h86
          obtain ⟨G, h94⟩ := id h93
          have h95 : EA B F G G F D := h94.1
          have h96 : BE B G D := h94.2.1
          have h97 : EA B F G F B A := h94.2.2
          have h98 : EA B A F B A F := «lemma:equalanglesreflexive» B A F h83
          have h99 : (BE A B B) ∨ (B = B) ∨ (BE A B B) := Or.inr (Or.inl h34)
          have h100 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h34)) h14
          have h101 : (BE A D F) ∨ (D = F) ∨ (BE A F D) := Or.inr (Or.inr (h80))
          have h102 : RA A F D := «lemma:ray4» A D F (Or.inr (Or.inr (h80))) h25
          have h103 : EA B A F B A D := «lemma:equalangleshelper» B A F B A F B D h98 h100 h102
          have h104 : EA F B A B A D := «lemma:equalanglestransitive» F B A B A F B A D h92 h103
          have h105 : EA B F G B A D := «lemma:equalanglestransitive» B F G F B A B A D h97 h104
          have h106 : DA B F D B A D := ⟨G, h95, h96, h105⟩
          exact h106
        · have h111 : NC A D F := by
            have hf : (CO A D F) → False := by
              intro h109
              have h110 : ¬(CO A D F) := h108
              exact h110 h109
            exact nc_of_not_co hf
          have h112 : (SS F D A B) ∨ (OS F A B D) := «lemma:twosides» A B F D h14 h24 h77 h9
          have h113 : (SS F B A D) ∨ (OS F A D B) := «lemma:twosides» A D F B h15 h23 h111 h10
          have h412 : DA B F D B A D := by
            rcases h112 with h115 | h281
            · have h279 : DA B F D B A D := by
                rcases h113 with h117 | h181
                · obtain ⟨H, h118⟩ := «lemma:insidecrossbar» F D A B h115 h117
                  have h119 : CO A F H := h118.1
                  have h120 : BE B H D := h118.2
                  have h121 : IC H J := «proposition:III.02» J F P Q B D H h1 h3 h4 h120
                  have h122 : CO B H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h120))))
                  have h123 : CO B D H := («lemma:collinearorder» B H D h122).2.2.2.1
                  have h124 : (A = F) ∨ (A = H) ∨ (F = H) ∨ (BE F A H) ∨ (BE A F H) ∨ (BE A H F) := h119
                  have h176 : BE A F H := by
                    rcases h124 with h126 | h131 | h138 | h145 | h167 | h169
                    · have h129 : BE A F H := by
                        have hf : (¬(BE A F H)) → False := by
                          intro h127
                          have h128 : NE A F := h25
                          exact h128 h126
                        exact Classical.byContradiction hf
                      exact h129
                    · have h136 : BE A F H := by
                        have hf : (¬(BE A F H)) → False := by
                          intro h132
                          have h133 : H = A := «lemma:equalitysymmetric» A H h131
                          have h134 : CO B D A := by subst h131; exact h123
                          have h135 : NC B D A := h6.2.2.2.2.2
                          exact nc_co_false h135 h134
                        exact Classical.byContradiction hf
                      exact h136
                    · have h143 : BE A F H := by
                        have hf : (¬(BE A F H)) → False := by
                          intro h139
                          have h140 : H = F := «lemma:equalitysymmetric» F H h138
                          have h141 : CO B D F := by subst h138; exact h123
                          have h142 : NC B D F := h6.2.2.2.2.1
                          exact nc_co_false h142 h141
                        exact Classical.byContradiction hf
                      exact h143
                    · have h165 : BE A F H := by
                        have hf : (¬(BE A F H)) → False := by
                          intro h146
                          have h147 : (H = F) ∨ (LT F H P Q) := «lemma:insidecircle» J F P Q H h1 h29 h121
                          have h148 : NE F H := («lemma:betweennotequal» F A H h145).2.2
                          have h149 : NE H F := «lemma:inequalitysymmetric» F H h148
                          have h158 : LT F H P Q := by
                            rcases h147 with h151 | h156
                            · have h154 : LT F H P Q := by
                                have hf : (¬(LT F H P Q)) → False := by
                                  intro h152
                                  have h153 : NE H F := h149
                                  exact h153 h151
                                exact Classical.byContradiction hf
                              exact h154
                            · exact h156
                          have h159 : EE F A F A := «cn:congruencereflexive» F A
                          have h160 : LT F A F H := ⟨A, h145, h159⟩
                          have h161 : LT F A P Q := «lemma:lessthantransitive» F A F H P Q h160 h158
                          have h162 : EE P Q F A := «lemma:congruencesymmetric» F A P Q h26
                          have h163 : LT F A F A := «lemma:lessthancongruence» F A P Q F A h161 h162
                          have h164 : ¬(LT F A F A) := «lemma:trichotomy2» F A F A h163
                          exact h164 h163
                        exact Classical.byContradiction hf
                      exact h165
                    · exact h167
                    · have h174 : BE A F H := by
                        have hf : (¬(BE A F H)) → False := by
                          intro h170
                          have h171 : OS A B D F := ⟨H, h169, h123, h8⟩
                          have h172 : OS F B D A := «lemma:oppositesidesymmetric» A B D F h171
                          have h173 : ¬(OS F B D A) := «lemma:samenotopposite» F A B D h5
                          exact h173 h172
                        exact Classical.byContradiction hf
                      exact h174
                  have h177 : NC F A B := («lemma:NCorder» A B F h77).2.2.1
                  have h178 : NC F A D := («lemma:NCorder» A D F h111).2.2.1
                  have h179 : DA B F D B A D := «proposition:III.20A» A F D B H h25 h21 h20 h17 h14 h9 h177 h178 h176 h120
                  exact h179
                · obtain ⟨W, h182⟩ := «proposition:10» A B h14
                  have h183 : BE A W B := h182.1
                  have h184 : SS B B A D := «lemma:samesidereflexive» A D B h10
                  have h185 : CO A A D := Or.inl h33
                  have h186 : (BE A W B) ∨ (W = B) ∨ (BE A B W) := Or.inl h183
                  have h187 : RA A B W := «lemma:ray4» A W B (Or.inl h183) h14
                  have h188 : SS B W A D := «lemma:sameside2» B B A D A W h184 h185 h187
                  have h189 : SS W B A D := («lemma:samesidesymmetric» B W A D h188).1
                  have h190 : OS B A D F := «lemma:oppositesidesymmetric» F A D B h181
                  have h191 : OS W A D F := «lemma:planeseparation» W B A D F h189 h190
                  obtain ⟨U, h192⟩ := id h191
                  have h193 : BE W U F := h192.1
                  have h194 : CO A D U := h192.2.1
                  have h195 : NC A D W := h192.2.2
                  have h196 : SS D F A B := («lemma:samesidesymmetric» F D A B h115).1
                  have h197 : CO A W B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h183))))
                  have h198 : NE W F := («lemma:betweennotequal» W U F h193).2.2
                  have h199 : (BE W U F) ∨ (F = U) ∨ (BE W F U) := Or.inl h193
                  have h200 : RA W F U := «lemma:ray4» W U F (Or.inl h193) h198
                  have h201 : SS D U A B := «lemma:sameside2» D F A B W U h196 h197 h200
                  have h202 : SS A A D B := «lemma:samesidereflexive» D B A h11
                  have h203 : CO B D B := Or.inr (Or.inl h34)
                  have h204 : CO D B B := («lemma:collinearorder» B D B h203).1
                  have h205 : BE B W A := «axiom:betweennesssymmetry» A W B h183
                  have h206 : (BE B W A) ∨ (A = W) ∨ (BE B A W) := Or.inl h205
                  have h207 : RA B A W := «lemma:ray4» B W A (Or.inl h205) h18
                  have h208 : SS A W D B := «lemma:sameside2» A A D B B W h202 h204 h207
                  obtain ⟨r, s, t, h209⟩ := id h208
                  have h210 : NC D B W := h209.2.2.2.2.2
                  have h211 : SS W A D B := («lemma:samesidesymmetric» A W D B h208).1
                  have h212 : SS A F D B := («lemma:samesidesymmetric» F A D B h13).1
                  have h213 : SS W F D B := «lemma:samesidetransitive» W A D B F h211 h212
                  have h214 : ¬(OS W D B F) := «lemma:samenotopposite» W F D B h213
                  obtain ⟨k, g, h, h215⟩ := id h201
                  have h216 : NC A B U := h215.2.2.2.2.2
                  have h217 : NE A U := («lemma:NCdistinct» A B U h216).2.2.1
                  have h218 : (A = D) ∨ (A = U) ∨ (D = U) ∨ (BE D A U) ∨ (BE A D U) ∨ (BE A U D) := h194
                  have h259 : BE A U D := by
                    rcases h218 with h220 | h225 | h230 | h238 | h245 | h257
                    · have h223 : BE A U D := by
                        have hf : (¬(BE A U D)) → False := by
                          intro h221
                          have h222 : NE A D := h15
                          exact h222 h220
                        exact Classical.byContradiction hf
                      exact h223
                    · have h228 : BE A U D := by
                        have hf : (¬(BE A U D)) → False := by
                          intro h226
                          have h227 : NE A U := h217
                          exact h227 h225
                        exact Classical.byContradiction hf
                      exact h228
                    · have h236 : BE A U D := by
                        have hf : (¬(BE A U D)) → False := by
                          intro h231
                          have h232 : U = D := «lemma:equalitysymmetric» D U h230
                          have h233 : BE W D F := by subst h230; exact h193
                          have h234 : CO D B D := Or.inr (Or.inl h35)
                          have h235 : OS W D B F := ⟨D, h233, h234, h210⟩
                          exact h214 h235
                        exact Classical.byContradiction hf
                      exact h236
                    · have h243 : BE A U D := by
                        have hf : (¬(BE A U D)) → False := by
                          intro h239
                          have h240 : CO A B A := Or.inr (Or.inl h33)
                          have h241 : OS D A B U := ⟨A, h238, h240, h9⟩
                          have h242 : ¬(OS D A B U) := «lemma:samenotopposite» D U A B h201
                          exact h242 h241
                        exact Classical.byContradiction hf
                      exact h243
                    · have h255 : BE A U D := by
                        have hf : (¬(BE A U D)) → False := by
                          intro h246
                          have h247 : CO D B D := Or.inr (Or.inl h35)
                          have h248 : OS A D B U := ⟨D, h245, h247, h11⟩
                          have h249 : OS W D B U := «lemma:planeseparation» W A D B U h211 h248
                          obtain ⟨Z, h250⟩ := id h249
                          have h251 : BE W Z U := h250.1
                          have h252 : CO D B Z := h250.2.1
                          have h253 : BE W Z F := «lemma:3.6b» W Z U F h251 h193
                          have h254 : OS W D B F := ⟨Z, h253, h252, h210⟩
                          exact h214 h254
                        exact Classical.byContradiction hf
                      exact h255
                    · exact h257
                  have h260 : NE U F := («lemma:betweennotequal» W U F h193).1
                  obtain ⟨K, M, h261⟩ := «postulate:line-circle» J F P Q F U h1 h32 h260
                  have h262 : CO U F K := h261.1
                  have h263 : BE U F M := h261.2.1
                  have h264 : ON K J := h261.2.2.1
                  have h265 : ON M J := h261.2.2.2.1
                  have h266 : BE K F M := h261.2.2.2.2
                  have h267 : EE F K F M := «lemma:radiiequal» J F P Q K M h1 h264 h265
                  have h268 : BE F U W := «axiom:betweennesssymmetry» W U F h193
                  have h269 : CO U F W := Or.inr (Or.inr (Or.inr (Or.inl h268)))
                  have h270 : U = U := «cn:equalityreflexive» U
                  have h271 : CO U F U := Or.inr (Or.inl h270)
                  have h272 : CO U F M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h263))))
                  have h273 : CO K M U := «lemma:collinear5» U F K M U h260 h262 h272 h271
                  have h274 : CO K M W := «lemma:collinear5» U F K M W h260 h262 h272 h269
                  have h275 : NC F A B := («lemma:NCorder» A B F h77).2.2.1
                  have h276 : NC F A D := («lemma:NCorder» A D F h111).2.2.1
                  have h277 : DA B F D B A D := «proposition:III.20» F A D B K M W U h21 h20 h9 h275 h276 h267 h266 h183 h259 h274 h273
                  exact h277
              exact h279
            · have h410 : DA B F D B A D := by
                rcases h113 with h283 | h381
                · obtain ⟨W, h284⟩ := «proposition:10» A D h15
                  have h285 : BE A W D := h284.1
                  have h286 : SS D D A B := «lemma:samesidereflexive» A B D h9
                  have h287 : CO A A B := Or.inl h33
                  have h288 : (BE A W D) ∨ (W = D) ∨ (BE A D W) := Or.inl h285
                  have h289 : RA A D W := «lemma:ray4» A W D (Or.inl h285) h15
                  have h290 : SS D W A B := «lemma:sameside2» D D A B A W h286 h287 h289
                  have h291 : SS W D A B := («lemma:samesidesymmetric» D W A B h290).1
                  have h292 : OS D A B F := «lemma:oppositesidesymmetric» F A B D h281
                  have h293 : OS W A B F := «lemma:planeseparation» W D A B F h291 h292
                  obtain ⟨U, h294⟩ := id h293
                  have h295 : BE W U F := h294.1
                  have h296 : CO A B U := h294.2.1
                  have h297 : NC A B W := h294.2.2
                  have h298 : SS B F A D := («lemma:samesidesymmetric» F B A D h283).1
                  have h299 : CO A W D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h285))))
                  have h300 : NE W F := («lemma:betweennotequal» W U F h295).2.2
                  have h301 : (BE W U F) ∨ (F = U) ∨ (BE W F U) := Or.inl h295
                  have h302 : RA W F U := «lemma:ray4» W U F (Or.inl h295) h300
                  have h303 : SS B U A D := «lemma:sameside2» B F A D W U h298 h299 h302
                  have h304 : SS A A B D := «lemma:samesidereflexive» B D A h8
                  have h305 : CO D B D := Or.inr (Or.inl h35)
                  have h306 : CO B D D := («lemma:collinearorder» D B D h305).1
                  have h307 : BE D W A := «axiom:betweennesssymmetry» A W D h285
                  have h308 : (BE D W A) ∨ (A = W) ∨ (BE D A W) := Or.inl h307
                  have h309 : RA D A W := «lemma:ray4» D W A (Or.inl h307) h19
                  have h310 : SS A W B D := «lemma:sameside2» A A B D D W h304 h306 h309
                  obtain ⟨r, s, t, h311⟩ := id h310
                  have h312 : NC B D W := h311.2.2.2.2.2
                  have h313 : SS W A B D := («lemma:samesidesymmetric» A W B D h310).1
                  have h314 : SS A F B D := («lemma:samesidesymmetric» F A B D h5).1
                  have h315 : SS W F B D := «lemma:samesidetransitive» W A B D F h313 h314
                  have h316 : ¬(OS W B D F) := «lemma:samenotopposite» W F B D h315
                  obtain ⟨k, g, h, h317⟩ := id h303
                  have h318 : NC A D U := h317.2.2.2.2.2
                  have h319 : NE A U := («lemma:NCdistinct» A D U h318).2.2.1
                  have h320 : (A = B) ∨ (A = U) ∨ (B = U) ∨ (BE B A U) ∨ (BE A B U) ∨ (BE A U B) := h296
                  have h361 : BE A U B := by
                    rcases h320 with h322 | h327 | h332 | h340 | h347 | h359
                    · have h325 : BE A U B := by
                        have hf : (¬(BE A U B)) → False := by
                          intro h323
                          have h324 : NE A B := h14
                          exact h324 h322
                        exact Classical.byContradiction hf
                      exact h325
                    · have h330 : BE A U B := by
                        have hf : (¬(BE A U B)) → False := by
                          intro h328
                          have h329 : NE A U := h319
                          exact h329 h327
                        exact Classical.byContradiction hf
                      exact h330
                    · have h338 : BE A U B := by
                        have hf : (¬(BE A U B)) → False := by
                          intro h333
                          have h334 : U = B := «lemma:equalitysymmetric» B U h332
                          have h335 : BE W B F := by subst h332; exact h295
                          have h336 : CO B D B := Or.inr (Or.inl h34)
                          have h337 : OS W B D F := ⟨B, h335, h336, h312⟩
                          exact h316 h337
                        exact Classical.byContradiction hf
                      exact h338
                    · have h345 : BE A U B := by
                        have hf : (¬(BE A U B)) → False := by
                          intro h341
                          have h342 : CO A D A := Or.inr (Or.inl h33)
                          have h343 : OS B A D U := ⟨A, h340, h342, h10⟩
                          have h344 : ¬(OS B A D U) := «lemma:samenotopposite» B U A D h303
                          exact h344 h343
                        exact Classical.byContradiction hf
                      exact h345
                    · have h357 : BE A U B := by
                        have hf : (¬(BE A U B)) → False := by
                          intro h348
                          have h349 : CO B D B := Or.inr (Or.inl h34)
                          have h350 : OS A B D U := ⟨B, h347, h349, h8⟩
                          have h351 : OS W B D U := «lemma:planeseparation» W A B D U h313 h350
                          obtain ⟨Z, h352⟩ := id h351
                          have h353 : BE W Z U := h352.1
                          have h354 : CO B D Z := h352.2.1
                          have h355 : BE W Z F := «lemma:3.6b» W Z U F h353 h295
                          have h356 : OS W B D F := ⟨Z, h355, h354, h312⟩
                          exact h316 h356
                        exact Classical.byContradiction hf
                      exact h357
                    · exact h359
                  have h362 : NE U F := («lemma:betweennotequal» W U F h295).1
                  obtain ⟨K, M, h363⟩ := «postulate:line-circle» J F P Q F U h1 h32 h362
                  have h364 : CO U F K := h363.1
                  have h365 : BE U F M := h363.2.1
                  have h366 : ON K J := h363.2.2.1
                  have h367 : ON M J := h363.2.2.2.1
                  have h368 : BE K F M := h363.2.2.2.2
                  have h369 : EE F K F M := «lemma:radiiequal» J F P Q K M h1 h366 h367
                  have h370 : BE F U W := «axiom:betweennesssymmetry» W U F h295
                  have h371 : CO U F W := Or.inr (Or.inr (Or.inr (Or.inl h370)))
                  have h372 : U = U := «cn:equalityreflexive» U
                  have h373 : CO U F U := Or.inr (Or.inl h372)
                  have h374 : CO U F M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h365))))
                  have h375 : CO K M U := «lemma:collinear5» U F K M U h362 h364 h374 h373
                  have h376 : CO K M W := «lemma:collinear5» U F K M W h362 h364 h374 h371
                  have h377 : NC F A B := («lemma:NCorder» A B F h77).2.2.1
                  have h378 : NC F A D := («lemma:NCorder» A D F h111).2.2.1
                  have h379 : DA B F D B A D := «proposition:III.20» F A D B K M U W h21 h20 h9 h377 h378 h369 h368 h361 h285 h375 h376
                  exact h379
                · have h408 : DA B F D B A D := by
                    have hf : (¬(DA B F D B A D)) → False := by
                      intro h382
                      obtain ⟨X, h383⟩ := id h281
                      have h384 : BE F X D := h383.1
                      have h385 : CO A B X := h383.2.1
                      have h386 : EE F X F X := «cn:congruencereflexive» F X
                      have h387 : LT F X F D := ⟨X, h384, h386⟩
                      have h388 : LT F X P Q := «lemma:lessthancongruence» F X F D P Q h387 h28
                      have h389 : (X = F) ∨ (LT F X P Q) := Or.inr (h388)
                      have h390 : IC X J := ⟨F, P, Q, h1, Or.inr (h388)⟩
                      have h391 : BE A X B := «lemma:III.02converse» J F P Q A B X h1 h29 h2 h3 h14 h385 h390
                      have h392 : BE D X F := «axiom:betweennesssymmetry» F X D h384
                      have h393 : NE D F := «lemma:inequalitysymmetric» F D h24
                      have h394 : (BE D X F) ∨ (F = X) ∨ (BE D F X) := Or.inl h392
                      have h395 : RA D F X := «lemma:ray4» D X F (Or.inl h392) h393
                      have h396 : SS F F A D := «lemma:samesidereflexive» A D F h111
                      have h397 : CO A D D := Or.inr (Or.inr (Or.inl h35))
                      have h398 : SS F X A D := «lemma:sameside2» F F A D D X h396 h397 h395
                      have h399 : (BE A X B) ∨ (B = X) ∨ (BE A B X) := Or.inl h391
                      have h400 : RA A B X := «lemma:ray4» A X B (Or.inl h391) h14
                      have h401 : SS B B A D := «lemma:samesidereflexive» A D B h10
                      have h402 : CO A A D := Or.inl h33
                      have h403 : SS B X A D := «lemma:sameside2» B B A D A X h401 h402 h400
                      have h404 : SS X B A D := («lemma:samesidesymmetric» B X A D h403).1
                      have h405 : SS F B A D := «lemma:samesidetransitive» F X A D B h398 h404
                      have h406 : ¬(OS F A D B) := «lemma:samenotopposite» F B A D h405
                      have h407 : OS F A D B := h381
                      exact h406 h407
                    exact Classical.byContradiction hf
                  exact h408
              exact h410
          exact h412
      exact h414
  exact h416

end Euclid
