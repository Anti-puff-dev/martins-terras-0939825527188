import MartinsTerras.Obligations

namespace MartinsTerras
noncomputable section

/-- Uma reta excepcional fora da diagonal não pode ter inclinação tendendo a 1.
    A exclusão quantitativa usa coeficientes fixos. -/
theorem exceptional_line_identity (a b X Y : ℝ) (hl : a*X+b*Y=0) :
    (a+b)*X=b*(X-Y) := by linear_combination hl

theorem exceptional_line_abs (a b X Y : ℝ) (hl : a*X+b*Y=0) :
    |a+b|*|X|=|b|*|X-Y| := by
  rw [← abs_mul,← abs_mul,exceptional_line_identity a b X Y hl]

/-- Subtrair duas compatibilidades cancela exatamente a correção de prefixo fixa. -/
theorem subtract_compatibility (Q A d₁ d₂ D₁ D₂ c e₁ e₂ : ℤ)
    (h₁ : Q*d₁+c+e₁=A*D₁) (h₂ : Q*d₂+c+e₂=A*D₂) :
    Q*(d₁-d₂)-A*(D₁-D₂)=e₂-e₁ := by
  linear_combination h₁-h₂

/-- Enunciado uniforme direto antes da transposição S-ádica. -/
def directPairs (k m p ell : ℕ) (c : ℤ) (offset K M : ℝ) : Finset (ℤ × ℤ) := by
  classical
  let L : ℤ := (2:ℤ)^(3*k+3)
  exact ((Finset.Icc (-L) L).product (Finset.Icc (-L) L)).filter fun d =>
    |d.1| ≤ (2:ℤ)^k ∧ (2:ℤ)^ell ∣ d.1-c ∧
    |(3:ℝ)^m*(d.1:ℝ)+offset-(2:ℝ)^(k+p)*(d.2:ℝ)| ≤ K*k*(3:ℝ)^m * exp2 (-M)

def DirectSeparation : Prop :=
  ∀ K ε : ℝ, 0 < K → 0 < ε → ∃ k0 : ℕ,
    ∀ k m p ell : ℕ, k0 ≤ k → m ≤ k → ell ≤ k → p ≤ 2*k →
      (0.46:ℝ)*k ≤ p-(g*m-k) → ∀ M : ℝ, -K ≤ M →
      |p+M-(g*m-ell)| ≤ K → ∀ (c : ℤ) (offset : ℝ),
      ((directPairs k m p ell c offset K M).card : ℝ) ≤ exp2 (ε*k)

/-- Para D fixado, as diferenças iniciais estão em um intervalo curto. -/
theorem fixed_D_diameter (d₁ d₂ centre K : ℝ)
    (h₁ : |d₁-centre| ≤ K) (h₂ : |d₂-centre| ≤ K) : |d₁-d₂| ≤ 2*K := by
  have h1 := abs_le.mp h₁
  have h2 := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end MartinsTerras
