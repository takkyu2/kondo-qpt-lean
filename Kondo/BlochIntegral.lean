module

public import Kondo.BlochPoint
public import Kondo.RevDomain

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bloch

open Real DOS Diffusion
open scoped ComplexConjugate

variable {N L : ℕ} [NeZero N] {x y a b z u v : ℂ} {s d g r t : ℝ}

variable {K : Honey L → Honey L → ℝ} {v : Bool → ℂ} {k : Point L}

open MeasureTheory Levels

theorem energy_int (v : Bool → ℂ) (k : Point L) (hd : 0 < d) :
    IntegrableOn (fun s => energy (kernel s) v k) (Set.Ioi d) :=
  integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun j _ =>
    (tail_integrable honey_symm hd (p,0) j).mul_const _

theorem energy_tails (v : Bool → ℂ) (k : Point L) (hd : 0 < d) :
    tails d (fun s => energy (kernel s) v k) = 2*energy (freeK (honeyJ L) d) v k := by
  let h (p : Bool) (j : Honey L) (s : ℝ) := kernel s (p,0) j * ‖v p-plane k v j‖^2
  have hi (p j) : IntegrableOn (h p j) (Set.Ioi d) :=
    (tail_integrable honey_symm hd (p,0) j).mul_const _
  change tails d (fun s => ∑ p, ∑ j, h p j s) = _
  rw [tails_sum hd (fun p s => ∑ j, h p j s)
    (fun p => integrable_finsetSum _ (fun j _ => hi p j)),energy,Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [tails_sum hd (h p) (hi p),Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold h kernel tails freeK freeTail
  rw [integral_mul_const,integral_mul_const]
  norm_num
  ring

theorem energy_floor (hd : 0 < d) (v : Bool → ℂ) (k : Point L)
    {f : ℝ → ℝ} {c : ℝ} (hf : IntegrableOn f (Set.Ioi 0))
    (hc : ∀ s ∈ Set.Ioc 0 d, f s ≤ c)
    (he : ∀ s, d < s → f s ≤ DOS.avg (loss v k s)) :
    (∫ s in Set.Ioi 0, f s) - d*c ≤ π*(2*energy (freeK (honeyJ L) d) v k) := by
  rw [← energy_tails v k hd]
  exact Reverse.tails_lower hd (energy_int _ _ hd) (fun _ _ => nonneg _ _ _) hf hc
    (fun s hs => (he s hs).trans_eq (energy_kernel _ _ (hd.trans hs)).symm)

end Bloch

end Kondo
