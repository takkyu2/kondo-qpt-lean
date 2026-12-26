module

public import Kondo.QuadBase

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

namespace Quad

variable {P : ℝ → ℝ} {A B C c : ℝ}

theorem critical (h : Quad P A B C) (hh : ∀ᶠ s in 𝓝 (0:ℝ), P s ≤ A) : C ≤ 0 := by
  obtain ⟨D,hd,h0,he⟩ := h
  have hx : Tendsto (fun s : ℝ => D s + D (-s)) (𝓝[≠] 0) (𝓝 (C+C)) := by
    have hv : ContinuousAt (fun s : ℝ => D s + D (-s)) 0 :=
      hd.add (hd.comp_of_eq continuousAt_id.neg (by simp))
    simpa [h0] using hv.continuousWithinAt.tendsto (s := {0}ᶜ)
  have he' : ∀ᶠ s in 𝓝[≠] (0:ℝ), D s + D (-s) ≤ 0 := by
    have hzn : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
      simpa using (show Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 (-(0:ℝ))) from tendsto_id.neg)
    have hu := hzn.eventually hh
    filter_upwards [nhdsWithin_le_nhds hh,nhdsWithin_le_nhds hu,self_mem_nhdsWithin] with s hp hn hs
    change s ≠ 0 at hs
    change P (-s) ≤ A at hn
    rw [he] at hp hn
    simp only [smul_eq_mul,neg_mul,neg_sq] at hp hn
    apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero hs)
    rw [mul_add]; linarith
  linarith only [le_of_tendsto hx he']

end Quad

end Pulse

end Kondo
