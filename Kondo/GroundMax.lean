module

public import Kondo.GroundEntries
public import Kondo.QuadSlope

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



variable {V : Type} [Fintype V] {A X Y B N D : Op V} {e a d c : ℝ}
    {i : Config V} {ω : Op V →ₗ[ℝ] ℝ}

variable {P : ℝ → Op V}

/-- Probe a two-term expansion by a linearly perturbed eigenvector. -/
theorem probe_max (L : Levels A) (hi : L.e i = e)
    (hq : Quad P 1 X D)
    (he : ∀ (s : ℝ) (M : Op V), column L i (Mᵀ * P s * M) ≤
      Real.exp (c*s^2) * column L i (Mᵀ * anchor A a e * M)) (N : Op V) :
    column L i ((X + Nᵀ)*N + (D + Nᵀ*X)) ≤
      c + column L i (Nᵀ * anchor A a e * N) := by
  have hc := (column L i).continuous_of_finiteDimensional
  have hh := (hq.probe N).image _ hc
  have hk := ((Quad.const (anchor A a e)).probe N).image _ hc
  rw [col_anchor L hi] at hk
  rw [col_one L i] at hh
  simp only [mul_one,mul_zero,zero_add,add_zero] at hh hk
  have hb := hh.compare hk (fun _ => col_nn _ _ _ _ _) (fun s => he s (1+s • N))
  rwa [mul_one c] at hb

theorem probe_estimate (L : Levels A) (hi : L.e i = e)
    (hq : Quad P 1 X D) (hx : Xᵀ = X) (hc : Cap (D - (1/2:ℝ) • X^2) d)
    (he : ∀ (s : ℝ) (M : Op V), column L i (Mᵀ * P s * M) ≤
      Real.exp (c*s^2) * column L i (Mᵀ * anchor A a e * M)) (N : Op V) :
    column L i (X*X)/2 + 2*column L i (X*N) +
        column L i (Nᵀ*N) - column L i (Nᵀ * anchor A a e * N) ≤ c + d := by
  have hh := probe_max L hi hq he N
  have hg := (abs_le.mp (hc.mean (column_state L i))).1
  have hN : column L i (Nᵀ*X) = column L i (X*N) := by
    rw [← (column_state L i).2.1 (Nᵀ*X),transpose_mul,transpose_transpose,hx]
  rw [add_mul,map_add,map_add,map_add,hN] at hh
  rw [map_sub,map_smul,smul_eq_mul,sq] at hg
  linarith only [hh,hg]

end Pulse

end Kondo
