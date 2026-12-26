module

public import Kondo.MeshFine
public import Kondo.MeshDecay
public import Kondo.MeshWindow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {n : ℕ} {dt T e β s : ℝ} {i j : Fin n}

/-- The small-mesh condition is eventually automatic for every nonzero energy. -/
def Near (dt e : ℝ) : Prop := |e|/2 ≤ |slope dt e| ∧ decay dt e ≤ 2

theorem near_limit (he : e ≠ 0) : ∀ᶠ d in 𝓝[≠] (0:ℝ), Near d e := by
  filter_upwards [(slope_limit e).abs.eventually_const_lt (half_lt_self (abs_pos.mpr he)),
    (decay_limit e).eventually_lt_const (by norm_num : (1:ℝ)<2)] with d hd h
  exact ⟨hd.le,h.le⟩

theorem line_card (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T) (e : ℝ) :
    schur (line n dt T e) ≤ 1/T := by
  apply schur_bound <;> apply from_rows (by positivity) <;> intro i <;>
    refine (sum_le_sum (g := fun _ => dt) (fun j _ => line_abs ht hd hn e _ _)).trans_eq ?_ <;>
    simpa using hn

theorem line_norm [NeZero n] (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (he : e ≠ 0) (h : Near dt e) : schur (line n dt T e) ≤ 4/|e| := by
  rw [le_div_iff₀ (abs_pos.mpr he)]
  have hu := mul_le_mul_of_nonneg_right h.1 (schur_pos (line n dt T e))
  linarith only [hu,line_slope ht hd hn e,h.2]

end Mesh

end Kondo
