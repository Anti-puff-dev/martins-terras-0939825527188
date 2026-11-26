import MartinsTerras.Energy

namespace MartinsTerras

noncomputable section

def aWeight : ℝ := 0.5763592424529269
def bWeight : ℝ := 0.2562840419336458
def cWeight : ℝ := 1-aWeight-bWeight
def tStar : ℝ := 0.6309297564280254
def lA : ℝ := 1.1305669362029025
def lB : ℝ := 0.8731553827678523
def lC : ℝ := 1.1403418392931424
def aSlope : ℝ := lA / Real.log 2
def bSlope : ℝ := lB / Real.log 2
def cSlope : ℝ := lC / Real.log 2
def aDual : ℝ := dual aWeight lA
def bDual : ℝ := dual bWeight lB
def cDual : ℝ := dual (1-aWeight) lC
def dDual : ℝ := dual (1-bWeight) lA-aDual
def dT : ℝ := Real.log ((1-tStar)/tStar)/Real.log 2
def fT : ℝ := H2 tStar+dT*(q-tStar)
def internal : ℝ := 0.010132
def saving : ℝ := 0.01013
def scalarUpper : ℝ := 0.939822517403564
def alpha : ℝ := H-saving

theorem weights_positive : 0 < aWeight ∧ 0 < bWeight ∧ 0 < cWeight := by
  norm_num [aWeight,bWeight,cWeight]

theorem weights_sum : aWeight+bWeight+cWeight = 1 := by unfold cWeight; ring

structure Sector where
  theta : ℝ
  x : ℝ
  z : ℝ
  sigma : ℝ
  ht : 0 ≤ theta
  hx : 0 ≤ x
  hx1 : x ≤ 1
  hz : 0 ≤ z
  hs : 0 ≤ sigma
  hts : theta+sigma ≤ 1

def beta (s : Sector) : ℝ := 1-s.theta+g*s.x-s.z
def d0 (s : Sector) : ℝ := 2*s.theta+s.sigma-1-g*s.x+2*s.z

def theta0 (s : Sector) : ℝ := min s.theta (d0 s)
def mixedCost (s : Sector) : ℝ := max 0 (d0 s-s.theta)

/-- Soma B+E após aplicar os majorantes duais, ainda antes da avaliação numérica.
    q*d0 e q*(tau+g*x-z) foram escritos usando q*g=1. -/
def raw (s : Sector) : ℝ :=
  beta s*fT-dT*s.x + s.theta*aDual + s.sigma*bDual +
  (1-s.theta-s.sigma)*cDual + theta0 s*dDual + cWeight*mixedCost s -
  aSlope*q*beta s - bSlope*(q*(2*s.theta+s.sigma-1+2*s.z)-s.x) -
  cSlope*(q*(1-s.theta-s.sigma-s.z)+s.x)

structure Coeff where
  K : ℝ
  T : ℝ
  X : ℝ
  Z : ℝ
  S : ℝ

def Coeff.eval (u : Coeff) (s : Sector) : ℝ :=
  u.K+u.T*s.theta+u.X*s.x+u.Z*s.z+u.S*s.sigma

def base : Coeff :=
  ⟨cDual-q*cSlope+q*bSlope+fT-q*aSlope,
   aDual-cDual+q*cSlope-2*q*bSlope-fT+q*aSlope,
   bSlope-cSlope+g*(fT-q*aSlope)-dT,
   -2*q*bSlope+q*cSlope-fT+q*aSlope,
   bDual-q*bSlope-cDual+q*cSlope⟩

def coI : Coeff := ⟨base.K-dDual,base.T+2*dDual,base.X-g*dDual,
  base.Z+2*dDual,base.S+dDual⟩
def coII : Coeff := ⟨base.K-cWeight,base.T+dDual+cWeight,base.X-g*cWeight,
  base.Z+2*cWeight,base.S+cWeight⟩

theorem expand_I (s : Sector) (h : d0 s ≤ s.theta) : raw s = coI.eval s := by
  have hc : d0 s-s.theta ≤ 0 := sub_nonpos.mpr h
  simp only [raw, theta0, mixedCost, min_eq_right h, max_eq_left hc,
    coI, base, Coeff.eval, beta, d0]
  ring

theorem expand_II (s : Sector) (h : s.theta ≤ d0 s) : raw s = coII.eval s := by
  have hc : 0 ≤ d0 s-s.theta := sub_nonneg.mpr h
  simp only [raw, theta0, mixedCost, min_eq_left h, max_eq_right hc,
    coII, base, Coeff.eval, beta, d0]
  ring

/-- Obrigações transcendentes. Os números foram verificados externamente por
    mpmath.iv, não pelo kernel Lean. São hipóteses explícitas, não axiomas.
    Uma prova integral deverá substituir cada campo por um teorema de intervalos. -/
structure AnalyticEnclosures : Prop where
  I_K : coI.K ≤ 1.879645034807125422
  I_T : coI.T ≤ 0.000000000000000512
  I_X : coI.X ≤ 0
  I_Z : coI.Z ≤ 0
  I_S : coI.S ≤ 0.000000000000000250
  II_K : coII.K ≤ 1.878031022430272481
  II_T : coII.T ≤ 0.001614012376853453
  II_X : coII.X ≤ 0
  II_Z : coII.Z ≤ 0
  II_S : coII.S ≤ 0.001614012376853453
  H_lo : 0.949955527188330634 ≤ H
  H_hi : H ≤ 0.949955527188330635

/-- Certificação algébrica das duas caixas, sem amostragem do domínio. -/
theorem scalar_bound (h : AnalyticEnclosures) (s : Sector) : raw s / 2 ≤ scalarUpper := by
  by_cases hc : d0 s ≤ s.theta
  · rw [expand_I s hc]
    have hT := mul_le_mul_of_nonneg_right h.I_T s.ht
    have hX := mul_nonpos_of_nonpos_of_nonneg h.I_X s.hx
    have hZ := mul_nonpos_of_nonpos_of_nonneg h.I_Z s.hz
    have hS := mul_le_mul_of_nonneg_right h.I_S s.hs
    have ht : s.theta ≤ 1 := by linarith [s.hts,s.hs]
    have hs : s.sigma ≤ 1 := by linarith [s.hts,s.ht]
    unfold Coeff.eval scalarUpper
    linarith [h.I_K,hT,hX,hZ,hS,ht,hs]
  · rw [expand_II s (le_of_lt (lt_of_not_ge hc))]
    have hT := mul_le_mul_of_nonneg_right h.II_T s.ht
    have hX := mul_nonpos_of_nonpos_of_nonneg h.II_X s.hx
    have hZ := mul_nonpos_of_nonpos_of_nonneg h.II_Z s.hz
    have hS := mul_le_mul_of_nonneg_right h.II_S s.hs
    unfold Coeff.eval scalarUpper
    linarith [h.II_K,hT,hX,hZ,hS,s.hts]

theorem scalar_economy (h : AnalyticEnclosures) (s : Sector) : raw s / 2 < H-internal := by
  have hh := scalar_bound h s
  unfold scalarUpper at hh
  unfold internal
  linarith [h.H_lo]

theorem reserve_positive : 0 < internal-saving := by norm_num [internal,saving]

theorem candidate_decimal (h : AnalyticEnclosures) :
    0.939825527188330634 ≤ alpha ∧ alpha ≤ 0.939825527188330635 := by
  unfold alpha saving
  constructor <;> linarith [h.H_lo,h.H_hi]

end
end MartinsTerras
