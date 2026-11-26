import MartinsTerras.Obligations

open scoped BigOperators
open Filter Topology
namespace MartinsTerras
noncomputable section

/-- Transferência escalar para cada setor. -/
theorem sector_estimate (h : AnalyticEnclosures) (s : SectorEstimate)
    (k : ℕ) (ε : ℝ) (hs : s.valid k ε) :
    (s.N : ℝ) ≤ exp2 ((H-internal+ε)*k) := by
  have hk : 0 ≤ (k:ℝ) := by positivity
  rcases hs with ⟨hW,hN⟩ | ⟨hBE,hN⟩
  · exact hN.trans (exp2_mono (mul_le_mul_of_nonneg_right (by linarith) hk))
  · have hsc := scalar_economy h s.sector
    have hh : (s.B+s.E+2*ε)*(k:ℝ) ≤ 2*((H-internal+ε)*k) := by
      have ht : s.B+s.E+2*ε ≤ 2*(H-internal+ε) := by linarith
      nlinarith [mul_le_mul_of_nonneg_right ht hk]
    have hsq := hN.trans (exp2_mono hh)
    rw [exp2_double] at hsq
    have hn : 0 ≤ (s.N:ℝ) := by positivity
    have hp := exp2_pos ((H-internal+ε)*k)
    nlinarith

/-- Enunciado condicional diádico. As hipóteses são explícitas e auditáveis. -/
theorem martinsTerras_dyadic_conditional (h : AnalyticEnclosures)
    (red : UniformSectorReduction) (absorb : PolynomialAbsorption) :
    ∃ k0 : ℕ, ∀ k ≥ k0, (dyadicCount k : ℝ) ≤ exp2 (alpha*k) := by
  let ε : ℝ := (internal-saving)/3
  have he : 0 < ε := by dsimp [ε]; linarith [reserve_positive]
  obtain ⟨k1,h1⟩ := red ε he
  obtain ⟨k2,h2⟩ := absorb ε he
  refine ⟨max k1 k2, ?_⟩
  intro k hk
  obtain ⟨J,s,hJ,hcover,hvalid⟩ := h1 k (le_trans (le_max_left _ _) hk)
  have hP := h2 k (le_trans (le_max_right _ _) hk)
  have hJ' : (J:ℝ) ≤ ((k+1:ℕ):ℝ)^16 := by exact_mod_cast hJ
  have hcover' : (dyadicCount k : ℝ) ≤ ∑ j ∈ Finset.range J, ((s j).N:ℝ) := by exact_mod_cast hcover
  have hsum : (∑ j ∈ Finset.range J, ((s j).N:ℝ)) ≤
      ∑ _j ∈ Finset.range J, exp2 ((H-internal+ε)*k) :=
    Finset.sum_le_sum fun j hj => sector_estimate h (s j) k ε (hvalid j hj)
  calc
    (dyadicCount k : ℝ) ≤ ∑ j ∈ Finset.range J, ((s j).N:ℝ) := hcover'
    _ ≤ ∑ _j ∈ Finset.range J, exp2 ((H-internal+ε)*k) := hsum
    _ = (J:ℝ)*exp2 ((H-internal+ε)*k) := by simp [nsmul_eq_mul]
    _ ≤ exp2 (ε*k)*exp2 ((H-internal+ε)*k) :=
      mul_le_mul_of_nonneg_right (hJ'.trans hP) (le_of_lt (exp2_pos _))
    _ = exp2 (ε*k+(H-internal+ε)*k) := (exp2_add _ _).symm
    _ ≤ exp2 (alpha*k) := by
      apply exp2_mono
      have hα : ε+(H-internal+ε) ≤ alpha := by
        dsimp [ε,alpha]; linarith [reserve_positive]
      calc
        ε*k+(H-internal+ε)*k = (ε+(H-internal+ε))*k := by ring
        _ ≤ alpha*k := mul_le_mul_of_nonneg_right hα (by positivity)

/-- Inclusão da população excepcional no conjunto resistente finito. -/
theorem exceptional_dyadic_step (k : ℕ) :
    (exceptionalBelow (2^(k+1))).card ≤
      (exceptionalBelow (2^k)).card + dyadicCount k := by
  classical
  have hsub : exceptionalBelow (2^(k+1)) ⊆ exceptionalBelow (2^k) ∪ dyadicSet k := by
    intro a ha
    simp only [exceptionalBelow, Finset.mem_filter, Finset.mem_range] at ha
    apply Finset.mem_union.mpr
    by_cases hlt : a < 2^k
    · left
      simpa only [exceptionalBelow,Finset.mem_filter,Finset.mem_range] using And.intro hlt ha.2
    · right
      simp only [dyadicSet,Finset.mem_filter,Finset.mem_Ico]
      exact ⟨⟨le_of_not_gt hlt,ha.1⟩,fun j _ => ha.2.2 j⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem exceptional_mono {X Y : ℕ} (h : X ≤ Y) :
    (exceptionalBelow X).card ≤ (exceptionalBelow Y).card := by
  classical
  apply Finset.card_le_card
  intro a ha
  simp only [exceptionalBelow,Finset.mem_filter,Finset.mem_range] at ha ⊢
  exact ⟨lt_of_lt_of_le ha.1 h,ha.2⟩

theorem dyadic_cover (X : ℕ) (hx : 0 < X) : ∃ k : ℕ, 2^k ≤ X ∧ X < 2^(k+1) := by
  induction X with
  | zero => omega
  | succ X ih =>
    by_cases hzero : X = 0
    · subst X; exact ⟨0,by norm_num,by norm_num⟩
    · obtain ⟨k,hk,hu⟩ := ih (by omega)
      by_cases hn : X+1 < 2^(k+1)
      · exact ⟨k,by omega,hn⟩
      · refine ⟨k+1,by omega,?_⟩
        rw [pow_succ]
        have hp : 0 < (2:ℕ)^(k+1) := by positivity
        omega

/-- A soma diádica é provada por indução. Usa a cota para todo k;
    os k iniciais podem ser absorvidos em uma constante. -/
theorem sum_dyadic (R K : ℝ) (hR : 1 < R) (hK : 0 ≤ K)
    (hd : ∀ k : ℕ, (dyadicCount k:ℝ) ≤ K*R^k) :
    ∀ k : ℕ, ((exceptionalBelow (2^k)).card:ℝ) ≤ (K+1)/(R-1)*R^k := by
  let C := (K+1)/(R-1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCR : C*(R-1)=K+1 := by
    dsimp [C]
    field_simp [ne_of_gt (sub_pos.mpr hR)]
  intro k
  change ((exceptionalBelow (2^k)).card:ℝ) ≤ C*R^k
  induction k with
  | zero =>
    have hz : (exceptionalBelow 1).card=0 := by
      classical
      have hh : exceptionalBelow 1 = ∅ := by
        ext a
        simp only [exceptionalBelow,Finset.mem_filter,Finset.mem_range,Finset.not_mem_empty]
        omega
      simp [hh]
    simpa [hz] using le_of_lt hC
  | succ k ih =>
    have hstep : ((exceptionalBelow (2^(k+1))).card:ℝ) ≤
        ((exceptionalBelow (2^k)).card:ℝ)+(dyadicCount k:ℝ) := by
      exact_mod_cast exceptional_dyadic_step k
    calc
      _ ≤ C*R^k+K*R^k := hstep.trans (add_le_add ih (hd k))
      _ ≤ C*R^(k+1) := by
        rw [pow_succ]
        have hCK : C+K ≤ C*R := by nlinarith [hCR]
        calc
          C*R^k+K*R^k = (C+K)*R^k := by ring
          _ ≤ (C*R)*R^k := mul_le_mul_of_nonneg_right hCK (by positivity)
          _ = C*(R^k*R) := by ring

/-- Teorema global em X, dado o majorante diádico com constante uniforme. -/
theorem global_from_dyadic (α K : ℝ) (ha : 0 < α) (hK : 0 ≤ K)
    (hd : ∀ k : ℕ, (dyadicCount k:ℝ) ≤ K*(exp2 α)^k) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X →
      (exceptionalCount X : ℝ) ≤ C*(X:ℝ)^α := by
  let R := exp2 α
  have hR : 1 < R := by
    change 1 < Real.exp (Real.log 2*α)
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (mul_pos (Real.log_pos (by norm_num)) ha)
  have hpow (k : ℕ) : R^k = exp2 (α*k) := by
    induction k with
    | zero => simp [exp2]
    | succ k ih =>
      rw [pow_succ,ih]
      change exp2 (α*(k:ℝ))*exp2 α = exp2 (α*((k+1:ℕ):ℝ))
      rw [← exp2_add]
      congr 1
      push_cast
      ring
  let C := (K+1)/(R-1)*R
  have hC0 : 0 < (K+1)/(R-1) := by positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro X hX
  obtain ⟨k,hk,hu⟩ := dyadic_cover X hX
  have hmono := exceptional_mono (X:=X+1) (Y:=2^(k+1)) (by omega)
  have hmono' : (exceptionalCount X:ℝ) ≤ ((exceptionalBelow (2^(k+1))).card:ℝ) := by
    exact_mod_cast hmono
  have hd' : ∀ j : ℕ, (dyadicCount j:ℝ) ≤ K*R^j := hd
  have hxpow : exp2 (α*k) ≤ (X:ℝ)^α := by
    have hbase : (2:ℝ)^k ≤ (X:ℝ) := by exact_mod_cast hk
    have hpos : 0 < (2:ℝ)^k := by positivity
    have hlog := Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr hpos)
      (Set.mem_Ioi.mpr (show 0 < (X:ℝ) by exact_mod_cast hX)) hbase
    rw [Real.log_pow] at hlog
    rw [Real.rpow_def_of_pos (show 0 < (X:ℝ) by exact_mod_cast hX)]
    unfold exp2
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hlog (le_of_lt ha)
    linarith
  calc
    _ ≤ ((exceptionalBelow (2^(k+1))).card:ℝ) := hmono'
    _ ≤ (K+1)/(R-1)*R^(k+1) := sum_dyadic R K hR hK hd' (k+1)
    _ = C*exp2 (α*k) := by rw [pow_succ,hpow]; dsimp [C]; ring
    _ ≤ C*(X:ℝ)^α := mul_le_mul_of_nonneg_left hxpow (by dsimp [C]; positivity)

/-- Dominação polinomial: derivada de um lema padrão de Mathlib. -/
theorem polynomial_absorption : PolynomialAbsorption := by
  intro ε he
  let r := exp2 (ε/2)
  have hr : 1 < r := by
    change 1 < Real.exp (Real.log 2*(ε/2))
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (mul_pos (Real.log_pos (by norm_num)) (by linarith))
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 16 hr
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n:ℝ)^16 / r^n < 1 :=
    hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hev
  have hp (n : ℕ) : r^n = exp2 ((ε/2)*n) := by
    induction n with
    | zero => simp [exp2]
    | succ n ih =>
      rw [pow_succ,ih]
      change exp2 ((ε/2)*(n:ℝ))*exp2 (ε/2) = exp2 ((ε/2)*((n+1:ℕ):ℝ))
      rw [← exp2_add]
      congr 1
      push_cast
      ring
  refine ⟨max N 1,?_⟩
  intro k hk
  have hkN : N ≤ k+1 := by have := le_trans (le_max_left N 1) hk; omega
  have hk1 : (1:ℕ) ≤ k := le_trans (le_max_right N 1) hk
  have hlt := (div_lt_iff₀ (pow_pos (lt_trans zero_lt_one hr) (k+1))).1 (hN (k+1) hkN)
  rw [one_mul,hp] at hlt
  have hkr : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk1
  have ht : (ε/2)*((k+1:ℕ):ℝ) ≤ ε*k := by push_cast; nlinarith
  exact (le_of_lt hlt).trans (exp2_mono ht)

/-- Conclusão condicional às obrigações de constantes e redução setorial. -/
theorem martinsTerras_global_conditional (h : AnalyticEnclosures)
    (red : UniformSectorReduction) (absorb : PolynomialAbsorption) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X →
      (exceptionalCount X : ℝ) ≤ C*(X:ℝ)^alpha := by
  obtain ⟨k0,hk0⟩ := martinsTerras_dyadic_conditional h red absorb
  have ha : 0 < alpha := by unfold alpha saving; linarith [h.H_lo]
  have hR : 1 < exp2 alpha := by
    unfold exp2
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (mul_pos (Real.log_pos (by norm_num)) ha)
  let K : ℝ := 1+∑ j ∈ Finset.range k0, (dyadicCount j:ℝ)
  have hK : 1 ≤ K := by
    dsimp [K]
    have hh : 0 ≤ ∑ j ∈ Finset.range k0, (dyadicCount j:ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  have hpow (k : ℕ) : (exp2 alpha)^k = exp2 (alpha*k) := by
    induction k with
    | zero => simp [exp2]
    | succ k ih =>
      rw [pow_succ,ih,← exp2_add]
      congr 1
      push_cast
      ring
  apply global_from_dyadic alpha K ha (by linarith)
  intro k
  rw [hpow]
  by_cases hlarge : k0 ≤ k
  · have hn := hk0 k hlarge
    calc
      _ ≤ exp2 (alpha*k) := hn
      _ ≤ K*exp2 (alpha*k) := by
        simpa using mul_le_mul_of_nonneg_right hK (le_of_lt (exp2_pos _))
  · have hmem : k ∈ Finset.range k0 := Finset.mem_range.mpr (lt_of_not_ge hlarge)
    have hs : (dyadicCount k:ℝ) ≤ ∑ j ∈ Finset.range k0, (dyadicCount j:ℝ) :=
      Finset.single_le_sum (fun j _ => by positivity) hmem
    have hsK : (dyadicCount k:ℝ) ≤ K := by dsimp [K]; linarith
    have hexp : 1 ≤ exp2 (alpha*k) := by
      have hh := exp2_mono (show 0 ≤ alpha*(k:ℝ) by positivity)
      simpa [exp2] using hh
    calc
      _ ≤ K := hsK
      _ ≤ K*exp2 (alpha*k) := by
        simpa using mul_le_mul_of_nonneg_left hexp (show 0 ≤ K by linarith)

/-- Forma final: a absorção polinomial é removida das hipóteses explícitas. -/
theorem martinsTerras_candidate (h : AnalyticEnclosures) (red : UniformSectorReduction) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X →
      (exceptionalCount X : ℝ) ≤ C*(X:ℝ)^alpha :=
  martinsTerras_global_conditional h red polynomial_absorption

end
end MartinsTerras
