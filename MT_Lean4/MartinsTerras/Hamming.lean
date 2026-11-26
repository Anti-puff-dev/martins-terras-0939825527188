import MartinsTerras.Core

namespace MartinsTerras

/-- Codificação em dois fluxos. select é a máscara previsível: depende somente
    do estado anterior, nunca do bit ainda não revelado. -/
def encodeTrace {S : Type} (select : S → Bool) (next : S → Bool → S) :
    S → List Bool → List Bool × List Bool
  | _, [] => ([], [])
  | s, x::xs =>
    let r := encodeTrace select next (next s x) xs
    if select s then (x::r.1, r.2) else (r.1, x::r.2)

/-- A codificação é injetiva para comprimento fixo. Não se paga pela máscara. -/
theorem encodeTrace_injective {S : Type} (select : S → Bool) (next : S → Bool → S)
    (xs ys : List Bool) (s : S) (hlen : xs.length = ys.length)
    (he : encodeTrace select next s xs = encodeTrace select next s ys) : xs = ys := by
  induction xs generalizing ys s with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hl : xs.length = ys.length := by simpa using hlen
      cases hb : select s with
      | false =>
        have h1 : (encodeTrace select next (next s x) xs).1 =
            (encodeTrace select next (next s y) ys).1 := by
          simpa [encodeTrace, hb] using congrArg Prod.fst he
        have h2 : x = y ∧ (encodeTrace select next (next s x) xs).2 =
            (encodeTrace select next (next s y) ys).2 := by
          simpa [encodeTrace, hb] using congrArg Prod.snd he
        obtain ⟨rfl, h2⟩ := h2
        have ht := ih ys (next s x) hl (Prod.ext h1 h2)
        simp [ht]
      | true =>
        have h1 : x = y ∧ (encodeTrace select next (next s x) xs).1 =
            (encodeTrace select next (next s y) ys).1 := by
          simpa [encodeTrace, hb] using congrArg Prod.fst he
        have h2 : (encodeTrace select next (next s x) xs).2 =
            (encodeTrace select next (next s y) ys).2 := by
          simpa [encodeTrace, hb] using congrArg Prod.snd he
        obtain ⟨rfl, h1⟩ := h1
        have ht := ih ys (next s x) hl (Prod.ext h1 h2)
        simp [ht]

noncomputable def H2 (t : ℝ) : ℝ := -(t*Real.log t+(1-t)*Real.log (1-t))/Real.log 2
noncomputable def q : ℝ := Real.log 2 / Real.log 3
noncomputable def g : ℝ := 1/q
noncomputable def H : ℝ := H2 q
noncomputable def F (t u : ℝ) : ℝ := t*H2 (u/(2*t))+(1-t)*H2 (u/(2*(1-t)))
noncomputable def R (t u : ℝ) : ℝ := H2 t-u-(1-u)*H2 ((t-u/2)/(1-u))
noncomputable def Jpoint (w t u : ℝ) : ℝ := H2 t+w*H2 u-R t u
noncomputable def dual (w l : ℝ) : ℝ :=
  w*Real.log (Real.exp (Real.log (1+Real.exp l)/w)+Real.exp ((Real.log 2+l/2)/w))/Real.log 2

/-- Conversão algébrica da identidade de entropia, sem pressupor a identidade. -/
theorem weighted_block (w t u : ℝ) (hFR : F t u + R t u = H2 u) :
    H2 t + w*F t u - (1-w)*R t u = Jpoint w t u := by
  unfold Jpoint
  linear_combination w*hFR

end MartinsTerras
