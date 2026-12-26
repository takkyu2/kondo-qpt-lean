module

public import Kondo.InterpUnder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Interpolate

open Thermo Kondo.Path Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B D X Y : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

theorem minor (h : DOS.WeakBox J g ℓ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (ht : 0 < T) (htg : T ≤ g/40)
    (hc : ∀ z, free (rkky (freeK J (g/20)) η) (T/g^2) ≤
        free (bentSpin (freeK J (g/20)) η z) (T/g^2))
    {P : V → V → ℝ} {f v x : V → ℝ}
    (he : Readout.Eigen (freeK J (g/20)) P e)
    (hx : ∀ k, x k ≤ e k * (f k*v k - (f k*v k)^2/2) - T/g^2/2*(f k)^2)
    (hr : ∀ i, ∑ j, |coeff P x i j| ≤ 100) :
    let K := freeK J (g/20)
    let ω := gibbs (H o J g 0) T false
    ∑ k, x k * Readout.mass η ω (P k) ≤
      ∑ k, (f k^2/8 * Readout.load K η ω (P k) + e k * v k^2/2) +
      0.05328*(Fintype.card V:ℝ)*exchangeErrorScale g := by
  have hg := h.pos
  have hk := DOS.kernel_symmetric hj (g/20)
  have hv := under he hk hx (by positivity) hc
  have hr' := row_sum h hj hp (coeff_symm P x) hr (Readout.scale P f)
  have hh := bound h ho hj hp ht htg hr'
  have hs (i j : V) : 0 ≤ freeK J (g/20) i j *
      (η i * η j * zz (gibbs (H o J g 0) T false) i j) :=
    mul_nonneg ((cutoff_kernel hj hp (show 0 < g/20 by positivity)).2.1 i j)
      (SpinSign.pair ho hj hp hg.le le_rfl ht false i j)
  dsimp only at hh ⊢
  rw [adjusted_eq hk (thermal_rotation _ _ _ _ _ _),spectral] at hh
  rw [sum_add_distrib]
  linarith only [hh,hv,Readout.damage_scale hs P f]


end Interpolate

end Kondo
