import EuclidAuto.Basic
import EuclidAuto.L_angledistinct
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_collinear4
import EuclidAuto.L_doublereverse
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.Prop04
import EuclidAuto.Prop10
import EuclidAuto.Prop15
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:16» (A B C D : 𝕄) (h1 : TR A B C) (h2 : BE B C D) :
    (AO B A C A C D) ∧ (AO C B A A C D) := by
  have h3 : NC A B C := h1
  have h6 : NE A C := by
    intro h4
    have h5 : CO A B C := Or.inr (Or.inl h4)
    exact nc_co_false h3 h5
  have h9 : NE B C := by
    intro h7
    have h8 : CO A B C := Or.inr (Or.inr (Or.inl h7))
    exact nc_co_false h3 h8
  obtain ⟨E, h11⟩ := «proposition:10» A C h6
  have h16 : NE B E := by
    intro h13
    have h14 : BE A B C := by have hr := (show BE A E C by bk); subst h13; exact hr
    have h15 : CO A B C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
    exact nc_co_false h3 h15
  obtain ⟨F, h18⟩ := «lemma:extension» B E E B h16 (by bk)
  have h23 : NE A C := by
    intro h20
    have h21 : CO A B C := Or.inr (Or.inl h20)
    exact nc_co_false (show NC A B C by bk) h21
  obtain ⟨G, h26⟩ := «lemma:extension» A C E C h23 (by bk)
  have h34 : NC B E A := by
    have hf : (CO B E A) → False := by
      intro h27
      have h28 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E C by bk)))))
      have h33 : CO A B C := «lemma:collinear4» E A B C (by bk) (by bk) (by bk)
      exact nc_co_false h3 h33
    exact nc_of_not_co hf
  have h37 : EA B E A C E F := («proposition:15» B E F A C (by bk) (by bk) h34).1
  have h40 : NC A E B := by
    have hf : (CO A E B) → False := by
      intro h38
      exact nc_co_false h34 (show CO B E A by bk)
    exact nc_of_not_co hf
  have h42 : EA A E B C E F := «lemma:equalanglestransitive» A E B B E A C E F (by bk) h37
  have h43 : EE B E F E := («lemma:doublereverse» E F E B (by bk)).1
  have h47 : NC E A B := by
    have hf : (CO E A B) → False := by
      intro h45
      exact nc_co_false h34 (show CO B E A by bk)
    exact nc_of_not_co hf
  have h51 : (EE A B C F) ∧ (EA E A B E C F) ∧ (EA E B A E F C) := «proposition:04» E A E C B F (by bk) (by bk) (by bk)
  have h55 : NC B A E := by
    have hf : (CO B A E) → False := by
      intro h53
      exact nc_co_false h47 (show CO E A B by bk)
    exact nc_of_not_co hf
  have h56 : RA A C E := «lemma:ray4» A E C (Or.inl (show BE A E C by bk)) h23
  have h58 : NE A B := («lemma:angledistinct» E A B E C F (by bk)).2.1
  have h60 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) h58
  have h63 : NC B A C := by
    have hf : (CO B A C) → False := by
      intro h61
      exact nc_co_false h3 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h65 : EA B A C B A E := «lemma:equalangleshelper» B A C B A C B E (by bk) h60 h56
  have h67 : EA B A C E A B := «lemma:equalanglestransitive» B A C B A E E A B h65 (by bk)
  have h68 : EA B A C E C F := «lemma:equalanglestransitive» B A C E A B E C F h67 (by bk)
  have h71 : RA C E A := «lemma:ray4» C A E (Or.inr (Or.inr ((show BE C E A by bk)))) (by bk)
  have h86 : NC E C F := by
    have hf : (CO E C F) → False := by
      intro h73
      have h74 : CO B E F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B E F by bk)))))
      have h79 : CO E B C := «lemma:collinear4» F E B C (by bk) (by bk) (by bk)
      have h80 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E C by bk)))))
      have h84 : CO C B A := «lemma:collinear4» E C B A (by bk) (by bk) (by bk)
      exact nc_co_false h3 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h89 : NE C F := by
    intro h87
    have h88 : CO E C F := Or.inr (Or.inr (Or.inl h87))
    exact nc_co_false h86 h88
  have h90 : RA C F F := «lemma:ray4» C F F (Or.inr (Or.inl (show F = F by bk))) h89
  have h92 : EA E C F A C F := «lemma:equalangleshelper» E C F E C F A F (by bk) h71 h90
  have h93 : EA B A C A C F := «lemma:equalanglestransitive» B A C E C F A C F h68 h92
  have h118 : NC D B F := by
    have hf : (CO D B F) → False := by
      intro h98
      have h100 : CO B E F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B E F by bk)))))
      have h104 : CO B D E := «lemma:collinear4» F B D E (by bk) (by bk) (by bk)
      have h106 : CO B C D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B C D by bk)))))
      have h110 : CO B E C := «lemma:collinear4» D B E C (by bk) (by bk) (by bk)
      have h112 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E C by bk)))))
      have h115 : CO C B A := «lemma:collinear4» E C B A (by bk) (by bk) (by bk)
      exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
    exact nc_of_not_co hf
  obtain ⟨H, h119⟩ := «postulate:Pasch-inner» D C B F E (by bk) (by bk) h118
  have h123 : RA C F H := «lemma:ray4» C H F (Or.inl (show BE C H F by bk)) h89
  have h125 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h126 : EA B A C A C H := «lemma:equalangleshelper» B A C A C F A H h93 h125 h123
  have h127 : EA B A C A C F := «lemma:equalangleshelper» B A C A C F A F h93 h125 h90
  have h129 : RA C A E := «lemma:ray5» C E A h71
  have h133 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h134 : EA B A C A C H := «lemma:equalanglestransitive» B A C B A C A C H (by bk) h126
  have h135 : AO B A C A C D := ⟨E, H, D, (show BE E H D by bk), h129, h133, h134⟩
  obtain ⟨e, h137⟩ := «proposition:10» B C (by bk)
  have h139 : CO B e C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B e C by bk)))))
  have h143 : NE A e := by
    intro h140
    have h141 : BE B A C := by have hr := (show BE B e C by bk); subst h140; exact hr
    have h142 : CO B A C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h141))))
    exact nc_co_false h63 h142
  obtain ⟨f, h145⟩ := «lemma:extension» A e e A h143 (by bk)
  have h150 : NE B C := by
    intro h147
    have h148 : CO B A C := Or.inr (Or.inl h147)
    exact nc_co_false (show NC B A C by bk) h148
  have h158 : NC A e B := by
    have hf : (CO A e B) → False := by
      intro h151
      have h152 : CO B e C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B e C by bk)))))
      have h157 : CO B A C := «lemma:collinear4» e B A C (by bk) (by bk) (by bk)
      exact nc_co_false h63 h157
    exact nc_of_not_co hf
  have h161 : EA A e B C e f := («proposition:15» A e f B C (by bk) (by bk) h158).1
  have h164 : NC B e A := by
    have hf : (CO B e A) → False := by
      intro h162
      exact nc_co_false h158 (show CO A e B by bk)
    exact nc_of_not_co hf
  have h166 : EA B e A C e f := «lemma:equalanglestransitive» B e A A e B C e f (by bk) h161
  have h167 : EE A e f e := («lemma:doublereverse» e f e A (by bk)).1
  have h171 : NC e B A := by
    have hf : (CO e B A) → False := by
      intro h169
      exact nc_co_false h158 (show CO A e B by bk)
    exact nc_of_not_co hf
  have h175 : (EE B A C f) ∧ (EA e B A e C f) ∧ (EA e A B e f C) := «proposition:04» e B e C A f (by bk) (by bk) (by bk)
  have h179 : NC A B e := by
    have hf : (CO A B e) → False := by
      intro h177
      exact nc_co_false h171 (show CO e B A by bk)
    exact nc_of_not_co hf
  have h180 : RA B C e := «lemma:ray4» B e C (Or.inl (show BE B e C by bk)) h150
  have h181 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h184 : NC A B C := by
    have hf : (CO A B C) → False := by
      intro h182
      exact nc_co_false h63 (show CO B A C by bk)
    exact nc_of_not_co hf
  have h186 : EA A B C A B e := «lemma:equalangleshelper» A B C A B C A e (by bk) h181 h180
  have h188 : EA A B C e B A := «lemma:equalanglestransitive» A B C A B e e B A h186 (by bk)
  have h189 : EA A B C e C f := «lemma:equalanglestransitive» A B C e B A e C f h188 (by bk)
  have h192 : RA C e B := «lemma:ray4» C B e (Or.inr (Or.inr ((show BE C e B by bk)))) (by bk)
  have h194 : NC e C f := «lemma:equalanglesNC» A B C e C f h189
  have h197 : NE C f := by
    intro h195
    have h196 : CO e C f := Or.inr (Or.inr (Or.inl h195))
    exact nc_co_false h194 h196
  have h198 : RA C f f := «lemma:ray4» C f f (Or.inr (Or.inl (show f = f by bk))) h197
  have h211 : NC e C f := by
    have hf : (CO e C f) → False := by
      intro h199
      have h200 : CO A e f := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A e f by bk)))))
      have h205 : CO e A C := «lemma:collinear4» f e A C (by bk) (by bk) (by bk)
      have h209 : CO C A B := «lemma:collinear4» e C A B (by bk) (by bk) (by bk)
      exact nc_co_false h63 (show CO B A C by bk)
    exact nc_of_not_co hf
  have h213 : EA e C f B C f := «lemma:equalangleshelper» e C f e C f B f (by bk) h192 h198
  have h214 : EA A B C B C f := «lemma:equalanglestransitive» A B C e C f B C f h189 h213
  have h241 : NC G A f := by
    have hf : (CO G A f) → False := by
      intro h221
      have h223 : CO A e f := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A e f by bk)))))
      have h227 : CO A G e := «lemma:collinear4» f A G e (by bk) (by bk) (by bk)
      have h229 : CO A C G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A C G by bk)))))
      have h233 : CO A e C := «lemma:collinear4» G A e C (by bk) (by bk) (by bk)
      have h235 : CO B e C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B e C by bk)))))
      have h238 : CO C A B := «lemma:collinear4» e C A B (by bk) (by bk) (by bk)
      exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
    exact nc_of_not_co hf
  obtain ⟨h, h242⟩ := «postulate:Pasch-inner» G C A f e (by bk) (by bk) h241
  have h248 : RA C h f := «lemma:ray4» C f h (Or.inr (Or.inr ((show BE C h f by bk)))) (by bk)
  have h249 : RA C f h := «lemma:ray5» C h f h248
  have h250 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h251 : EA A B C B C h := «lemma:equalangleshelper» A B C B C f B h h214 h250 h249
  have h252 : EA A B C B C f := «lemma:equalangleshelper» A B C B C h B f h251 h250 h248
  have h255 : RA C e B := «lemma:ray4» C B e (Or.inr (Or.inr ((show BE C e B by bk)))) (by bk)
  have h256 : RA C B e := «lemma:ray5» C e B h255
  have h258 : RA C G G := «lemma:ray4» C G G (Or.inr (Or.inl (show G = G by bk))) (by bk)
  have h259 : EA A B C B C h := «lemma:equalanglestransitive» A B C A B C B C h (by bk) h251
  have h260 : AO A B C B C G := ⟨e, h, G, (show BE e h G by bk), h256, h258, h259⟩
  have h268 : NC G C B := by
    have hf : (CO G C B) → False := by
      intro h261
      have h262 : CO A C G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A C G by bk)))))
      have h266 : CO C B A := «lemma:collinear4» G C B A h261 (by bk) (by bk)
      exact nc_co_false h3 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h269 : EA G C B D C A := («proposition:15» G C A B D (by bk) (by bk) h268).1
  have h278 : NC A C D := by
    have hf : (CO A C D) → False := by
      intro h270
      have h272 : CO B C D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B C D by bk)))))
      have h276 : CO C A B := «lemma:collinear4» D C A B (by bk) (by bk) (by bk)
      exact nc_co_false h3 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h280 : AO A B C G C B := «lemma:angleorderrespectscongruence» A B C B C G G C B h260 (by bk)
  have h283 : NC D C A := by
    have hf : (CO D C A) → False := by
      intro h281
      exact nc_co_false h278 (show CO A C D by bk)
    exact nc_of_not_co hf
  have h285 : EA G C B A C D := «lemma:equalanglestransitive» G C B D C A A C D h269 (by bk)
  have h288 : AO A B C A C D := «lemma:angleorderrespectscongruence» A B C G C B A C D (by bk) (by bk)
  have h291 : NC C B A := by
    have hf : (CO C B A) → False := by
      intro h289
      exact nc_co_false h3 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h293 : AO C B A A C D := «lemma:angleorderrespectscongruence2» A B C A C D C B A h288 (by bk)
  exact (show (AO B A C A C D) ∧ (AO C B A A C D) by bk)

end Euclid
