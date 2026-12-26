module

public import Kondo.TileLimit
public import Kondo.TileSlope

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

def quotient (g u T h : ℝ) := (limit g u T 0-limit g u T h)/h

theorem finite_secant (ht : 0 < T) (g u : ℝ) (hh : 0 < h) (m : ℕ) :
    (density g u T 0 m-density g u T h m)/h ∈ Set.Icc (0:ℝ) (1/2) := by
  have he := compare_field ht g u h 0 m
  rw [moment_zero] at he
  constructor
  · exact div_nonneg (by linarith only [he]) hh.le
  rw [div_le_iff₀ hh]
  linarith only [compare_field ht g u 0 h m,
    mul_le_mul_of_nonneg_left (le_of_abs_le (moment_bound ht g u h m)) hh.le]

theorem secant (ht : 0 < T) (g u : ℝ) (hh : 0 < h) :
    quotient g u T h ∈ Set.Icc (0:ℝ) (1/2) :=
  isClosed_Icc.mem_of_tendsto (((limit_law ht g u 0).sub (limit_law ht g u h)).div_const h)
    (Eventually.of_forall (finite_secant ht g u hh))

theorem rising (ht : 0 < T) (g u : ℝ) :
    MonotoneOn (quotient g u T) (Set.Ioi 0) := by
  intro a ha b _ hab
  exact le_of_tendsto_of_tendsto
    (((limit_law ht g u 0).sub (limit_law ht g u a)).div_const a)
    (((limit_law ht g u 0).sub (limit_law ht g u b)).div_const b)
    (Eventually.of_forall (monotone ht g u ha hab))

theorem from_right (ht : 0 < T) (g u : ℝ) :
    Tendsto (quotient g u T) (𝓝[>] 0) (𝓝 (sInf (quotient g u T '' Set.Ioi 0))) := by
  have hl : BddBelow (quotient g u T '' Set.Ioi 0) :=
    ⟨0,by rintro _ ⟨x,hx,rfl⟩; exact (secant ht g u hx).1⟩
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hb.trans_le (csInf_le hl (Set.mem_image_of_mem _ hx))
  · intro b hb
    obtain ⟨_,⟨a,ha,rfl⟩,h₁⟩ := exists_lt_of_csInf_lt
      ((Set.nonempty_Ioi : (Set.Ioi (0:ℝ)).Nonempty).image _) hb
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with x hx h₂
    exact lt_of_le_of_lt (rising ht g u hx ha (le_of_lt h₂)) h₁

end Tiling

end Kondo
