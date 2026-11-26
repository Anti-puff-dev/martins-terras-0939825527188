import Mathlib

/-! Verificador aritmético racional. A prova de correção semântica dos intervalos
    para `Real.log` e `Real.exp` é ainda uma obrigação formal. As funções abaixo
    verificam as séries e as caudas racionais de forma independente do mpmath. -/
namespace MartinsTerras.RationalChecker

structure Bounds where
  lo : ℚ
  hi : ℚ

def addOK (a b c : Bounds) : Bool := decide (c.lo ≤ a.lo+b.lo ∧ a.hi+b.hi ≤ c.hi)
def subOK (a b c : Bounds) : Bool := decide (c.lo ≤ a.lo-b.hi ∧ a.hi-b.lo ≤ c.hi)
def cornersOK (a b c : Bounds) (op : ℚ → ℚ → ℚ) : Bool :=
  [op a.lo b.lo, op a.lo b.hi, op a.hi b.lo, op a.hi b.hi].all
    fun x => decide (c.lo ≤ x ∧ x ≤ c.hi)
def mulOK (a b c : Bounds) : Bool := cornersOK a b c (· * ·)
def divOK (a b c : Bounds) : Bool := decide (0 < b.lo ∨ b.hi < 0) && cornersOK a b c (· / ·)

def logKernel (x : ℚ) : Bounds :=
  let u := (x-1)/(x+1)
  let s := 2*(List.range 64).foldl (fun acc j => acc+u^(2*j+1)/((2*j+1:ℕ):ℚ)) 0
  let tail := 2*u^129/(129*(1-u*u))
  ⟨s,s+tail⟩

def scale (m : ℤ) : ℚ := if 0 ≤ m then (2:ℚ)^m.natAbs else 1/(2:ℚ)^m.natAbs

def logPair (x : ℚ) (m : ℤ) : Bounds :=
  let r := logKernel (x/scale m)
  let l := logKernel 2
  ⟨r.lo+min ((m:ℚ)*l.lo) ((m:ℚ)*l.hi),r.hi+max ((m:ℚ)*l.lo) ((m:ℚ)*l.hi)⟩

def logOK (a : Bounds) (m n : ℤ) (b : Bounds) : Bool :=
  decide (1 ≤ a.lo/scale m ∧ a.lo/scale m ≤ 2 ∧
          1 ≤ a.hi/scale n ∧ a.hi/scale n ≤ 2 ∧
          b.lo ≤ (logPair a.lo m).lo ∧ (logPair a.hi n).hi ≤ b.hi)

def expPair (x : ℚ) (m : ℕ) : Bounds :=
  let v := |x|/(2:ℚ)^m
  let s := (List.range 64).foldl (fun acc j => acc+v^j/(j.factorial:ℚ)) 0
  let e := 2*v^64/(Nat.factorial 64:ℚ)
  let a := s^(2^m)
  let b := (s+e)^(2^m)
  if x < 0 then ⟨1/b,1/a⟩ else ⟨a,b⟩

def expOK (a : Bounds) (m n : ℕ) (b : Bounds) : Bool :=
  decide (|a.lo|/(2:ℚ)^m ≤ 1 ∧ |a.hi|/(2:ℚ)^n ≤ 1 ∧
          b.lo ≤ (expPair a.lo m).lo ∧ (expPair a.hi n).hi ≤ b.hi)

end MartinsTerras.RationalChecker
