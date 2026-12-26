module

public import Kondo.TileDensity

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

open Thermo

variable {V W D : Type} [Fintype V] [Fintype W] [Fintype D] {e : D × V ≃ W}
  {o p : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {A B : Op V}
  {g u h T : ℝ} {m n l : ℕ}

theorem vanishes (c : ℝ) : Tendsto (fun m : ℕ => c/((4*m+6:ℕ):ℝ)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f:=fun x : ℕ => x)
    (fun x => show x ≤ 4*x+6 by omega) tendsto_id)

theorem converges (ht : 0 < T) (g u h : ℝ) :
    ∃ z, Tendsto (density g u T h) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((vanishes 24).eventually
    (gt_mem_nhds (half_pos hε)))
  refine ⟨M,fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  apply (both ht g u h m n).trans_lt
  linarith only [hM m hm,hM n hn]

def limit (g u T h : ℝ) := limUnder atTop (density g u T h)

theorem limit_law (ht : 0 < T) (g u h : ℝ) :
    Tendsto (density g u T h) atTop (𝓝 (limit g u T h)) :=
  tendsto_nhds_limUnder (converges ht g u h)

end Tiling

end Kondo
