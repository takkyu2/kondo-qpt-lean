module

public import Kondo.CWalkSplit
public import Kondo.CWalkPartial
public import Kondo.RevDomain
public import Kondo.RevMajor
public import Kondo.CubicNorm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CWalk

open DOS Kondo.Cubic Real Reverse
open scoped ComplexConjugate

variable {m n l i j r N : ℕ} {s d g : ℝ}

open Levels

theorem kernel_total (m : ℕ) (hd : 0 < d) :
    tails d (qSq (cubeJ m) 0) = 2 * Cubic.total (kernel m d) := by
  rw [tails_qSq cube_symm hd,kernelNorm,← row hd 0]
  congr 1
  exact sum_congr rfl fun i _ => kernel_symmetric cube_symm _ _ _

theorem lower (hd : 0 < d) (hl : l ≤ m) :
    π/(2*√6)*value l - d*(4/3) ≤ π * (2 * Cubic.total (kernel m d)) := by
  rw [← partial_integral,← kernel_total m hd]
  exact tails_lower hd (qSq_int cube_symm hd _) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (partial_int l) (fun s hs => (bracket hs.1 hl).1.trans (cube_q _ hs.1))
    (fun s hs => (bracket (hd.trans hs) hl).1)

theorem upper (hd : 0 < d) (hl : l ≤ m) :
    π * (2 * Cubic.total (kernel m d)) ≤ π/(2*√6)*value l + μ l/d + (4/3)*d := by
  have hf := qSq_int (J := cubeJ m) cube_symm hd 0
  have hc (s : ℝ) (hs : s ∈ Set.Ioc d (2*d)) : qSq (cubeJ m) 0 s ≤ 4/3*d/d := by
    rw [mul_div_cancel_right₀ _ hd.ne']
    exact cube_q _ (hd.trans hs.1)
  have hh := int_upper (B := μ l) hd hf (partial_int l) (partial_pos l)
    (fun s hs => (bracket (hd.trans hs) hl).2)
  rw [partial_integral] at hh
  rw [← kernel_total m hd]
  exact (tails_upper hd hf hc).trans (add_le_add_left hh _)

end CWalk

end Kondo
