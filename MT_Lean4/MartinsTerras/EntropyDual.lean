import MartinsTerras.Obligations

/-! Prova proposta do majorante dual por duas aplicações da desigualdade de Gibbs.
    Os extremos t=0,1 são tratados diretamente, sem divisão por zero. -/
namespace MartinsTerras
noncomputable section

def entropyNat (t : ℝ) : ℝ := -(t*Real.log t+(1-t)*Real.log (1-t))

theorem weighted_log_bound (x p : ℝ) (hx : 0 < x) (hp : 0 < p) :
    x*(Real.log p-Real.log x) ≤ p-x := by
  calc
    x*(Real.log p-Real.log x) = x*Real.log (p/x) := by
      rw [Real.log_div (ne_of_gt hp) (ne_of_gt hx)]
    _ ≤ x*(p/x-1) := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hp hx)) (le_of_lt hx)
    _ = p-x := by field_simp [ne_of_gt hx] <;> ring

/-- Entropia binária em base natural: princípio variacional log-sum-exp. -/
theorem binary_logsum (t a b : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    entropyNat t + (1-t)*a+t*b ≤ Real.log (Real.exp a+Real.exp b) := by
  by_cases ht : t=0
  · subst t
    have hh := Real.log_le_log (Real.exp_pos a) (show Real.exp a ≤ Real.exp a+Real.exp b by linarith [Real.exp_pos b])
    simpa [entropyNat] using hh
  by_cases ht' : t=1
  · subst t
    have hh := Real.log_le_log (Real.exp_pos b) (show Real.exp b ≤ Real.exp a+Real.exp b by linarith [Real.exp_pos a])
    simpa [entropyNat] using hh
  have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
  have hcomp : 0 < 1-t := by have := lt_of_le_of_ne ht1 ht'; linarith
  let s := Real.exp a+Real.exp b
  have hs : 0 < s := by dsimp [s]; positivity
  have h1 := weighted_log_bound (1-t) (Real.exp a/s) hcomp (div_pos (Real.exp_pos a) hs)
  have h2 := weighted_log_bound t (Real.exp b/s) hpos (div_pos (Real.exp_pos b) hs)
  rw [Real.log_div (ne_of_gt (Real.exp_pos a)) (ne_of_gt hs),Real.log_exp] at h1
  rw [Real.log_div (ne_of_gt (Real.exp_pos b)) (ne_of_gt hs),Real.log_exp] at h2
  have hsum : Real.exp a/s+Real.exp b/s=1 := by
    rw [← add_div]; change s/s=1; exact div_self (ne_of_gt hs)
  change entropyNat t + (1-t)*a+t*b ≤ Real.log s
  unfold entropyNat
  linarith [h1,h2,hsum]

/-- O lema dual enunciado em Obligations.lean, derivado por Gibbs. -/
theorem entropy_dual : EntropyDualInput := by
  intro w t u l hw _hw1 ht0 ht1 hu0 hu
  have hut : u ≤ 2*t := le_trans hu (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have huc : u ≤ 2*(1-t) := le_trans hu (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  have hu1 : u ≤ 1 := by linarith
  let v := (t-u/2)/(1-u)
  have hv0 : 0 ≤ v := by dsimp [v]; exact div_nonneg (by linarith) (by linarith)
  have hv1 : v ≤ 1 := by
    by_cases he : u=1
    · simp [v,he]
    · dsimp [v]
      apply (div_le_iff₀ (show 0 < 1-u by linarith [lt_of_le_of_ne hu1 he])).2
      linarith
  have hrel : t=(1-u)*v+u/2 := by
    by_cases he : u=1
    · have ht : t=1/2 := by linarith
      simp [he,ht]
    · dsimp [v]
      field_simp [show 1-u ≠ 0 by intro hh; apply he; linarith]
      <;> ring
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let A := Real.log (1+Real.exp l)
  let B := L+l/2
  have h1 : entropyNat v+v*l ≤ A := by
    simpa [A] using binary_logsum v 0 l hv0 hv1
  have h1' := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu1)
  have h2 := mul_le_mul_of_nonneg_left (binary_logsum u (A/w) (B/w) hu0 hu1) (le_of_lt hw)
  have hcancel : w*(entropyNat u+(1-u)*(A/w)+u*(B/w)) =
      w*entropyNat u+(1-u)*A+u*B := by field_simp [ne_of_gt hw] <;> ring
  rw [hcancel] at h2
  have hrel' : l*t=(1-u)*(v*l)+u*(l/2) := by rw [hrel] <;> ring
  have hj : Jpoint w t u * L = w*entropyNat u+u*L+(1-u)*entropyNat v := by
    unfold Jpoint R H2 entropyNat
    change (-(t*Real.log t+(1-t)*Real.log (1-t))/L+w*(-(u*Real.log u+(1-u)*Real.log (1-u))/L)-
      (-(t*Real.log t+(1-t)*Real.log (1-t))/L-u-(1-u)*(-(v*Real.log v+(1-v)*Real.log (1-v))/L)))*L = _
    field_simp [ne_of_gt hL]
    <;> ring
  have hd : dual w l*L=w*Real.log (Real.exp (A/w)+Real.exp (B/w)) := by
    unfold dual
    change (w*Real.log (Real.exp (A/w)+Real.exp (B/w))/L)*L = _
    field_simp [ne_of_gt hL]
  apply (mul_le_mul_right hL).mp
  change Jpoint w t u*L ≤ (dual w l-l*t/L)*L
  rw [mul_sub,hj,hd,div_mul_cancel₀ _ (ne_of_gt hL)]
  dsimp [B] at h2
  linarith [h1',h2,hrel']

end
end MartinsTerras
