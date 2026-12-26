module

public import Kondo.MeshLine

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {n : ℕ} {dt T e β s : ℝ} {i j : Fin n}

theorem decay_limit (e : ℝ) : Tendsto (fun d => decay d e) (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto (fun d : ℝ => d) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa [decay] using ((h.mul_const e).neg.rexp)

theorem slope_limit (e : ℝ) : Tendsto (fun d => slope d e) (𝓝[≠] 0) (𝓝 e) := by
  have hd : HasDerivAt (fun d : ℝ => 1 - decay d e) e 0 := by
    simpa [decay] using ((((hasDerivAt_id' (0:ℝ)).mul_const e).neg.exp).const_sub 1)
  simpa [slope,decay,div_eq_inv_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hd)

def err (β d e : ℝ) := |decay d e - 1| + |e - slope d e| *β
def lag (β d e : ℝ) := |d| * (|decay d e| + |slope d e| *β)

theorem err_limit (β e : ℝ) : Tendsto (fun d => err β d e) (𝓝[≠] 0) (𝓝 0) := by
  simpa [err] using (((decay_limit e).sub_const 1).abs.add
    (((slope_limit e).const_sub e).abs.mul_const β))

theorem lag_limit (β e : ℝ) : Tendsto (fun d => lag β d e) (𝓝[≠] 0) (𝓝 0) := by
  have h : Tendsto (fun d : ℝ => d) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa [lag] using (h.abs.mul ((decay_limit e).abs.add ((slope_limit e).abs.mul_const β)))

end Mesh

end Kondo
