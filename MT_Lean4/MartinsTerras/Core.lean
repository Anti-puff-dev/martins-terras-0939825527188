import Mathlib

/-! Núcleo aritmético. T é a aplicação abreviada, e não a aplicação 3n+1 não abreviada. -/
namespace MartinsTerras

def step (a : ℕ) : ℕ := if a % 2 = 0 then a / 2 else (3*a+1)/2

def orbit : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => step (orbit k a)

def weight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => weight k a + orbit k a % 2

def corr : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => 3^(orbit k a % 2) * corr k a + 2^k * (orbit k a % 2)

theorem two_step (a : ℕ) : 2 * step a = 3^(a%2) * a + a%2 := by
  have hm : a % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : a % 2 = 0
  · simp [step, h] <;> omega
  · have h1 : a % 2 = 1 := by omega
    simp [step, h, h1] <;> omega

theorem affine (k a : ℕ) : 2^k * orbit k a = 3^(weight k a)*a + corr k a := by
  induction k with
  | zero => simp [orbit, weight, corr]
  | succ k ih =>
    calc
      2^(k+1) * orbit (k+1) a = 2^k * (2 * step (orbit k a)) := by
        simp only [orbit, pow_succ]; ring
      _ = 2^k * (3^(orbit k a % 2)*orbit k a + orbit k a % 2) := by rw [two_step]
      _ = 3^(orbit k a % 2)*(2^k * orbit k a) + 2^k*(orbit k a % 2) := by ring
      _ = 3^(weight (k+1) a)*a + corr (k+1) a := by
        rw [ih]; simp only [weight, corr, pow_add]; ring

theorem orbit_add (k h a : ℕ) : orbit (k+h) a = orbit h (orbit k a) := by
  induction h with
  | zero => simp [orbit]
  | succ h ih => simp only [Nat.add_succ, orbit, ih]

/-- A congruência circular resulta da subtração de duas identidades afins.
    A divisibilidade é escrita com testemunha inteira, sem divisão modular. -/
theorem circular_congruence (S H R Z Z' Y Y' C C' D : ℤ)
    (h : H*Y = S*Z+C) (h' : H*Y' = S*Z'+C')
    (hc : Y'-Y = R*D) :
    S ∣ (C'-C-H*R*D) := by
  refine ⟨Z-Z', ?_⟩
  calc
    C'-C-H*R*D = C'-C-H*(Y'-Y) := by rw [hc]; ring
    _ = S*(Z-Z') := by linear_combination h - h'

/-- Relação de transporte afim. As correções são normalizadas pela potência 3^m. -/
theorem transport (Q A d D e e' : ℝ)
    (hQ : 0 < Q) (h : Q*(d+e'-e) = A*D) :
    d = A*D/Q + e-e' := by
  have hh : A*D/Q = d+e'-e := by
    apply (div_eq_iff (ne_of_gt hQ)).2
    calc
      A*D = Q*(d+e'-e) := h.symm
      _ = (d+e'-e)*Q := by ring
  rw [hh]; ring

/-- Se o estado inverso é uma unidade módulo 3, a transição exclui 1 módulo 9. -/
theorem angular_mod9 (u v : ℤ) (h : u = 1+3*v) (hv : v % 3 ≠ 0) :
    u % 3 = 1 ∧ u % 9 ≠ 1 := by omega

end MartinsTerras
