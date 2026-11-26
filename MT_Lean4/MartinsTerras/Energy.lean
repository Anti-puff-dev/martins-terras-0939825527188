import MartinsTerras.Hamming

open scoped BigOperators
namespace MartinsTerras

/-- Energia total em classes e transferência para um subconjunto admissível. -/
theorem quadratic_transfer {ι : Type*} [DecidableEq ι] (s all : Finset ι)
    (hs : s ⊆ all) (A : ι → ℝ) (N : ℝ) (hN : 0 ≤ N)
    (hA : ∀ i, 0 ≤ A i) (hcount : N ≤ ∑ i ∈ s, A i) :
    N^2 ≤ (s.card : ℝ) * ∑ i ∈ all, A i ^ 2 := by
  have hsum : 0 ≤ ∑ i ∈ s, A i := Finset.sum_nonneg (fun i _ => hA i)
  have h1 : N^2 ≤ (∑ i ∈ s, A i)^2 := by nlinarith
  have h2 : (∑ i ∈ s, A i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, A i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) A
  have h3 : (∑ i ∈ s, A i ^ 2) ≤ ∑ i ∈ all, A i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => sq_nonneg (A i))
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))

/-- Os três expoentes referem-se ao mesmo conjunto de colisões. -/
theorem triple_bound (E EA EB EM a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : a+b+c=1) (hA : E ≤ EA) (hB : E ≤ EB) (hM : E ≤ EM) :
    E ≤ a*EA+b*EB+c*EM := by
  have h1 := mul_le_mul_of_nonneg_left hA ha
  have h2 := mul_le_mul_of_nonneg_left hB hb
  have h3 := mul_le_mul_of_nonneg_left hM hc
  calc
    E = (a+b+c)*E := by rw [hs, one_mul]
    _ ≤ a*EA+b*EB+c*EM := by linarith

/-- Eliminação das distâncias em quatro blocos após aplicação do dual. -/
theorem triple_identity (W RH h0 h1 hB hC cost a b c : ℝ) (hs : a+b+c=1) :
    a*(W-RH+h0+h1)+b*(W-RH+hB+hC)+c*(W-RH+h0+hC+cost) =
    W-RH+(1-b)*h0+a*h1+b*hB+(1-a)*hC+c*cost := by
  linear_combination (W-RH+h0+hC)*hs

end MartinsTerras
