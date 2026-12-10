import EuclidAuto.Basic
import EuclidAuto.L_3_6c
import EuclidAuto.L_3_7b
import EuclidAuto.L_NChelper
import EuclidAuto.L_PGhelper
import EuclidAuto.L_RTsymmetric
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_anglesumswap
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_crossbar
import EuclidAuto.L_diagonalsbisect
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_equaltriangle
import EuclidAuto.L_extension
import EuclidAuto.L_fivehelper
import EuclidAuto.L_layoff
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_parallelNC
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray1
import EuclidAuto.L_ray2
import EuclidAuto.L_ray3
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_samesidetransitive
import EuclidAuto.Prop29
import EuclidAuto.Prop31short
import EuclidAuto.Prop33
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:EuclidOriginal» (A E B C F D U V W : 𝕄) (h1 : BE A E B) (h2 : BE C F D) (h3 : OS A E F D) (h4 : AS B E F E F D U V W) :
    ∃ X, (BE A E X) ∧ (BE C F X) := by
  obtain ⟨G, h5⟩ := id h3
  have h9 : OS D E F A := «lemma:oppositesidesymmetric» A E F D h3
  obtain ⟨H, h10⟩ := id h9
  have h19 : NC C D E := by
    have hf : (CO C D E) → False := by
      intro h14
      have h15 : CO C D F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h2)))))
      have h17 : CO D E F := «lemma:collinear4» C D E F h14 h15 (by bk)
      exact nc_co_false (show NC D E F by bk) h17
    exact nc_of_not_co hf
  obtain ⟨P, Q, J, h20⟩ := «proposition:31short» C F D E h2 h19
  obtain ⟨L, h28⟩ := «lemma:extension» F E E F (by bk) (by bk)
  have h53 : NC E F P := by
    have hf : (CO E F P) → False := by
      intro h32
      have h33 : CO P E Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P E Q by bk)))))
      have h39 : CO E P E := Or.inr (Or.inl (show E = E by bk))
      have h40 : CO F Q E := «lemma:collinear5» E P F Q E (by bk) (by bk) (by bk) h39
      have h44 : CO Q E Q := Or.inr (Or.inl (show Q = Q by bk))
      have h47 : CO F P Q := «lemma:collinear5» Q E F P Q (by bk) (by bk) (by bk) h44
      have h50 : CO C D F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h2)))))
      have h51 : PR P Q F D := «lemma:collinearparallel» P Q C D F (by bk) h50 (by bk)
      have h52 : NC P Q F := («lemma:parallelNC» P Q F D h51).1
      exact nc_co_false h52 (show CO P Q F by bk)
    exact nc_of_not_co hf
  have h54 : CO E F J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE E J F by bk))))))
  have h55 : OS P E F D := ⟨J, (show BE P J D by bk), h54, h53⟩
  have h56 : (EA P E F E F D) ∧ (EA L E Q E F D) ∧ (RT Q E F E F D) := «proposition:29» P Q C D E F L (by bk) (by bk) h2 (by bk) h55
  have h60 : AS E F D B E F U V W := «lemma:anglesumswap» B E F E F D U V W h4
  have h61 : RT E F D Q E F := «lemma:RTsymmetric» Q E F E F D (by bk)
  have h62 : AO B E F Q E F := «lemma:fivehelper» E F D B E F U V W Q E F h60 h61
  have h73 : NC Q E F := by
    have hf : (CO Q E F) → False := by
      intro h63
      have h64 : CO P E Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P E Q by bk)))))
      have h70 : CO E Q E := Or.inr (Or.inl (show E = E by bk))
      have h71 : CO F P E := «lemma:collinear5» E Q F P E (by bk) (by bk) (by bk) h70
      exact nc_co_false h53 (show CO E F P by bk)
    exact nc_of_not_co hf
  have h76 : AO B E F F E Q := «lemma:angleorderrespectscongruence» B E F Q E F F E Q h62 (by bk)
  obtain ⟨M, N, I, h77⟩ := id h76
  have h82 : NE E M := «lemma:raystrict» E F M (by bk)
  have h83 : NE E I := «lemma:raystrict» E Q I (by bk)
  have h84 : RA E M F := «lemma:ray5» E F M (by bk)
  have h85 : RA E I Q := «lemma:ray5» E Q I (by bk)
  have h86 : CO E F M := «lemma:rayimpliescollinear» E F M (by bk)
  have h87 : CO E Q I := «lemma:rayimpliescollinear» E Q I (by bk)
  have h101 : NC M E I := by
    have hf : (CO M E I) → False := by
      intro h88
      have h92 : CO E M E := Or.inr (Or.inl (show E = E by bk))
      have h93 : CO I F E := «lemma:collinear5» E M I F E h82 (by bk) (by bk) h92
      have h97 : CO E I E := Or.inr (Or.inl (show E = E by bk))
      have h98 : CO Q F E := «lemma:collinear5» E I Q F E h83 (by bk) (by bk) h97
      exact nc_co_false (show NC F E Q by bk) (show CO F E Q by bk)
    exact nc_of_not_co hf
  have h102 : TR M E I := h101
  obtain ⟨a, h103⟩ := «lemma:crossbar» M E I N F Q h102 (by bk) h84 h85
  obtain ⟨S, h109⟩ := «lemma:extension» D F E Q (by bk) (by bk)
  have h117 : CO D F C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D F C by bk)))))
  have h118 : CO D F S := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D F S by bk)))))
  have h120 : CO D F D := Or.inr (Or.inl (show D = D by bk))
  have h121 : CO C S D := «lemma:collinear5» D F C S D (by bk) h117 h118 h120
  have h123 : PR P Q S D := «lemma:collinearparallel» P Q C D S (by bk) (by bk) (by bk)
  have h125 : CO D F S := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D F S by bk)))))
  have h128 : PR P Q F S := «lemma:collinearparallel» P Q D S F (by bk) (by bk) (by bk)
  have h131 : CO P Q E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE P E Q by bk))))))
  have h132 : PR S F E Q := «lemma:collinearparallel» S F P Q E (by bk) h131 (by bk)
  have h137 : CO E F E := Or.inr (Or.inl (show E = E by bk))
  have h139 : SS D Q E F := ⟨P, J, E, h54, h137, (show BE D J P by bk), (show BE Q E P by bk), (show NC E F D by bk), (show NC E F Q by bk)⟩
  have h144 : CO F D F := Or.inr (Or.inl (show F = F by bk))
  have h145 : NC F S E := «lemma:NChelper» F D E F S (by bk) h144 (by bk) (by bk)
  have h147 : CO E F F := Or.inr (Or.inr (Or.inl (show F = F by bk)))
  have h148 : OS S E F D := ⟨F, (show BE S F D by bk), h147, (show NC E F S by bk)⟩
  have h150 : OS D E F S := «lemma:oppositesidesymmetric» S E F D h148
  have h151 : OS Q E F S := «lemma:planeseparation» Q D E F S (by bk) h150
  have h152 : OS S E F Q := «lemma:oppositesidesymmetric» Q E F S h151
  obtain ⟨Y, h153⟩ := «lemma:PGhelper» E Q S F (by bk) h152
  have h158 : (PR S E F Q) ∧ (EE S E F Q) := «proposition:33» S F E Q Y h132 (by bk) (by bk) (by bk)
  have h162 : PG S F Q E := ⟨(show PR S F Q E by bk), (show PR S E F Q by bk)⟩
  obtain ⟨Z, h163⟩ := «lemma:diagonalsbisect» S F Q E h162
  have h166 : (BE S Z Q) ∧ (EE S Z Z Q) := (show MI S Z Q by bk)
  have h169 : (BE F Z E) ∧ (EE F Z Z E) := (show MI F Z E by bk)
  obtain ⟨X, h179⟩ := «postulate:Euclid5» Q Z S E F a (by bk) (by bk) (by bk) (by bk) (by bk) (by bk)
  have h182 : (BE E a N) ∨ (N = a) ∨ (BE E N a) := «lemma:ray1» E N a (by bk)
  have h183 : SS Q Q E F := «lemma:samesidereflexive» E F Q (by bk)
  have h184 : CO E E F := Or.inl (show E = E by bk)
  have h185 : SS Q I E F := «lemma:sameside2» Q Q E F E I h183 h184 (by bk)
  have h192 : NC E F I := by
    have hf : (CO E F I) → False := by
      intro h186
      have h189 : CO E I E := Or.inr (Or.inl (show E = E by bk))
      have h190 : CO F E Q := «lemma:collinear5» E I F E Q h83 (by bk) h189 (by bk)
      exact nc_co_false (show NC E F Q by bk) (show CO E F Q by bk)
    exact nc_of_not_co hf
  have h193 : SS I I E F := «lemma:samesidereflexive» E F I h192
  have h196 : RA M I N := «lemma:ray4» M N I (Or.inl (show BE M N I by bk)) (by bk)
  have h197 : SS I N E F := «lemma:sameside2» I I E F M N h193 (by bk) h196
  have h200 : SS N Q E F := «lemma:samesidetransitive» N I E F Q (by bk) (by bk)
  have h201 : OS A E F B := ⟨E, h1, h137, (show NC E F A by bk)⟩
  have h210 : NC E F B := by
    have hf : (CO E F B) → False := by
      intro h202
      have h205 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      have h207 : CO E B E := Or.inr (Or.inl (show E = E by bk))
      have h208 : CO F E A := «lemma:collinear5» E B F E A (by bk) (by bk) h207 (by bk)
      exact nc_co_false (show NC E F A by bk) (show CO E F A by bk)
    exact nc_of_not_co hf
  have h212 : SS B D E F := ⟨A, E, H, h137, (show CO E F H by bk), (show BE B E A by bk), (show BE D H A by bk), h210, (show NC E F D by bk)⟩
  have h213 : SS B Q E F := «lemma:samesidetransitive» B D E F Q h212 h139
  have h215 : SS B N E F := «lemma:samesidetransitive» B Q E F N h213 (by bk)
  have h216 : NE E N := «lemma:ray2» E N a (by bk)
  obtain ⟨K, h218⟩ := «lemma:layoff» E N E B h216 (by bk)
  have h222 : SS B K E F := «lemma:sameside2» B N E F E K h215 h184 (by bk)
  obtain ⟨d, b, c, h223⟩ := id h222
  have h227 : TR E K F := (show NC E K F by bk)
  have h229 : TR E B F := (show NC E B F by bk)
  have h232 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl (show F = F by bk))) (by bk)
  have h233 : EA B E F F E K := «lemma:equalangleshelper» B E F F E N F K (by bk) h232 (by bk)
  have h235 : EA B E F K E F := «lemma:equalanglestransitive» B E F F E K K E F h233 (by bk)
  have h236 : B = K := «lemma:equaltriangle» E B F K h229 h227 h222 h235 (by bk)
  have h237 : RA E N B := by have hr := (show RA E N K by bk); subst h236; exact hr
  have h238 : RA E B a := «lemma:ray3» E N B a h237 (by bk)
  have h239 : (BE E a B) ∨ (B = a) ∨ (BE E B a) := «lemma:ray1» E B a h238
  have h254 : BE A E X := by
    rcases h239 with h241 | h245 | h250
    · have h242 : BE A E a := «lemma:3.6c» A E B a h1 h241
      have h243 : BE A E X := «lemma:3.7b» A E a X h242 (by bk)
      exact h243
    · have h247 : BE A E a := by subst h245; exact h1
      have h248 : BE A E X := «lemma:3.7b» A E a X h247 (by bk)
      exact h248
    · have h251 : BE A E a := «lemma:3.7b» A E B a h1 h250
      have h252 : BE A E X := «lemma:3.7b» A E a X h251 (by bk)
      exact h252
  have h255 : RA F D X := ⟨S, (show BE S F X by bk), (show BE S F D by bk)⟩
  have h256 : (BE F X D) ∨ (D = X) ∨ (BE F D X) := «lemma:ray1» F D X h255
  have h268 : BE C F X := by
    rcases h256 with h258 | h261 | h265
    · have h259 : BE C F X := «lemma:3.6c» C F D X h2 h258
      exact h259
    · have h263 : BE C F X := by subst h261; exact h2
      exact h263
    · have h266 : BE C F X := «lemma:3.7b» C F D X h2 h265
      exact h266
  exact ⟨X, (show (BE A E X) ∧ (BE C F X) by bk)⟩

end Euclid
