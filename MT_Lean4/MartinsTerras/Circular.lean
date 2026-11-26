import MartinsTerras.Core

namespace MartinsTerras

/-! Certificado FINITO da recorrência F_b, para ζ = 3/5.
    Numerador comum N_b(c), denominador D_b. Nenhuma aproximação decimal.
    A identificação da recorrência com a soma infinita de caminhos é uma
    obrigação analítica separada, indicada em Obligations.lean. -/
def potentialNum (c : ℕ) : ℕ := if c % 3 = 1 then 3 else 5

def circDen : ℕ → ℕ
  | 0 => 5
  | b+1 => circDen b * (5^(2*3^(b+1)) - 3^(2*3^(b+1)))

def circTable : ℕ → Array ℕ
  | 0 => #[0,3,5]
  | b+1 =>
    let prev := circTable b
    let Q := 3^(b+2)
    let P := 2*3^(b+1)
    ((List.range Q).map fun c =>
      if c%3 = 0 then 0 else
        (List.range P).foldl (fun total j =>
          let t := ((2^(j+1))*c)%Q
          if t%3 = 1 ∧ t%9 ≠ 1 then
            total + 3^j * 5^(P-j) * prev[(t-1)/3]!
          else total) 0).toArray

def checkCircular (b : ℕ) : Bool :=
  let tab := circTable b
  (List.range (3^(b+1))).all fun c =>
    decide (c%3 = 0 ∨ 2000*5*tab[c]! < 2653*circDen b*potentialNum c)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem circular_level4_certificate : checkCircular 4 = true := by
  native_decide

end MartinsTerras
