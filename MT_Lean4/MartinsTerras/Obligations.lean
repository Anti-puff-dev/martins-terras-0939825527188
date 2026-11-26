import MartinsTerras.Scalar

open scoped BigOperators
namespace MartinsTerras

noncomputable section

def resists (a k : ℕ) : Prop := ∀ j ≤ k, a ≤ orbit j a
def neverDescends (a : ℕ) : Prop := ∀ j, a ≤ orbit j a

def dyadicSet (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2^k) (2^(k+1))).filter (fun a => resists a (3*k))
def dyadicCount (k : ℕ) : ℕ := (dyadicSet k).card

def exceptionalBelow (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range X).filter (fun a => 0<a ∧ neverDescends a)
def exceptionalCount (X : ℕ) : ℕ := (exceptionalBelow (X+1)).card

def exp2 (t : ℝ) : ℝ := Real.exp (Real.log 2*t)

theorem exp2_pos (t : ℝ) : 0 < exp2 t := Real.exp_pos _
theorem exp2_mono : Monotone exp2 := by
  intro u v huv
  unfold exp2
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv (le_of_lt (Real.log_pos (by norm_num))))
theorem exp2_add (u v : ℝ) : exp2 (u+v) = exp2 u * exp2 v := by
  unfold exp2
  rw [mul_add, Real.exp_add]
theorem exp2_double (u : ℝ) : exp2 (2*u) = (exp2 u)^2 := by
  rw [show 2*u=u+u by ring,exp2_add]; ring

def height (a j : ℕ) : ℝ := g*(weight j a : ℝ)-(j:ℝ)

/-- Formula do produto S-ádico (v_p escrito separadamente para vetores não nulos).
    A definição usa padicValInt; a importação do teorema dos subespaços é pendente.
    A formulação operacional abaixo evita assumir uma estimativa de Collatz. -/
def localAbs (p : ℕ) (x : ℤ) : ℝ :=
  if x = 0 then 0 else (p:ℝ) ^ (-(padicValNat p x.natAbs : ℝ))
def subspaceProduct (X Y : ℤ) : ℝ :=
  |(X:ℝ)*((X:ℝ)-(Y:ℝ))| * localAbs 2 (X*Y) * localAbs 3 (X*Y)

/-- Instância externa precisa do teorema de Schmidt–Schlickewei utilizada no artigo.
    Cada reta é codificada por uma forma linear inteira não nula. -/
def SubspaceInput : Prop :=
  ∀ e : ℝ, 0 < e → ∃ L : Finset (ℤ × ℤ),
    (∀ l ∈ L, l.1 ≠ 0 ∨ l.2 ≠ 0) ∧
    ∀ X Y : ℤ, (X ≠ 0 ∨ Y ≠ 0) → Nat.Coprime X.natAbs Y.natAbs →
      subspaceProduct X Y ≤ (max (X.natAbs : ℝ) (Y.natAbs : ℝ)) ^ (-e) →
      ∃ l ∈ L, l.1*X+l.2*Y=0

/-- Enunciado preciso do núcleo misto a ser derivado de SubspaceInput.
    a0 é comprimento de prefixo fixado; nC é peso do bloco final.
    Nenhuma hipótese de distribuição aleatória. -/
def mixedPairs (k m p a0 nC : ℕ) (c2 c3 : ℤ) (K : ℝ) : Finset (ℤ × ℤ) := by
  classical
  let L : ℤ := (2:ℤ)^(3*k+3)
  exact ((Finset.Icc (-L) L).product (Finset.Icc (-L) L)).filter fun d =>
    |d.1| ≤ (2:ℤ)^k ∧
    (2:ℤ)^a0 ∣ d.1-c2 ∧ (3:ℤ)^nC ∣ d.2-c3 ∧
    |(3:ℝ)^m*(d.1:ℝ)-(2:ℝ)^(k+p)*(d.2:ℝ)| ≤ K*k*(3:ℝ)^m

def mixedExponent (k m p a0 nC : ℕ) : ℝ :=
  max 0 ((k:ℝ)-a0-p+g*m-k-g*nC)

/-- A etapa uniforme de separação mista não está provada neste projeto. -/
def MixedSeparation : Prop :=
  ∀ K ε : ℝ, 0 < K → 0 < ε → ∃ k0 : ℕ,
    ∀ k m p a0 nC : ℕ, k0 ≤ k → m ≤ k → p ≤ 2*k → a0 ≤ k → nC ≤ m →
      (0.46:ℝ)*k ≤ p-(g*m-k) → ∀ c2 c3 : ℤ,
      ((mixedPairs k m p a0 nC c2 c3 K).card : ℝ) ≤
        exp2 (mixedExponent k m p a0 nC + ε*k)

/-- Lema dual a demonstrar para todos os pesos (inclusive os extremos por continuidade). -/
def EntropyDualInput : Prop := ∀ w t u l : ℝ,
  0 < w → w ≤ 1 → 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 2*min t (1-t) →
  Jpoint w t u ≤ dual w l-l*t/Real.log 2

/-- Dados de um setor após a contagem de palavras, a transferência quadrática,
    a separação direta/mista e a aplicação do majorante dual.
    A ligação desses dados com as órbitas é a obrigação UniformSectorReduction. -/
structure SectorEstimate where
  sector : Sector
  N : ℕ
  W : ℝ
  B : ℝ
  E : ℝ

def SectorEstimate.valid (s : SectorEstimate) (k : ℕ) (ε : ℝ) : Prop :=
  (s.W ≤ H-internal ∧ (s.N:ℝ) ≤ exp2 ((s.W+ε)*k)) ∨
  (s.B+s.E ≤ raw s.sector ∧ (s.N:ℝ)^2 ≤ exp2 ((s.B+s.E+2*ε)*k))

/-- Obrigação principal: produzir setores reais, não apenas uma cota assumida
    para o número total de exceções. A cardinalidade da família é polinomial.
    O expoente 16 é conservador (comprimentos, pesos, distâncias e cortes). -/
def UniformSectorReduction : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k ≥ k0,
    ∃ J : ℕ, ∃ s : ℕ → SectorEstimate,
      J ≤ (k+1)^16 ∧ dyadicCount k ≤ ∑ j ∈ Finset.range J, (s j).N ∧
      ∀ j ∈ Finset.range J, (s j).valid k ε

/-- Passo assintótico elementar a fechar com o lema de dominação exponencial
    de polinômios de Mathlib. Não é uma hipótese sobre Collatz. -/
def PolynomialAbsorption : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k ≥ k0, ((k+1:ℕ):ℝ)^16 ≤ exp2 (ε*k)

end
end MartinsTerras
