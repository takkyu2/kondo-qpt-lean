module

public import Kondo.SquareBand
public import Kondo.SquareCorners
public import Kondo.SquareVolume

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluctuation

open Kondo.Flow

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {A B : Op V} {g u T h s δ : ℝ} {m : ℕ}

theorem nn [dv : DecidableEq V] (hw : State ω) (f : V → ℝ) : 0 ≤ ω (M f*M f) := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  have h := hw.2.2 (M f)
  rw [OrderingField.trans] at h
  exact h

theorem Region.all (d : Region g u T) :
    ∀ᶠ m : ℕ in atTop, ∀ (c : Bool) (f : Cube m → ℝ), (∀ i, |f i| ≤ 1) →
    let n := (Fintype.card (Cube m):ℝ)
    let A := H (ordering _) (cubeJ m) g u
    gibbs A T c (M f*M f) ≤ 6*(1024+g/T)*n*(1+Real.log (n+1)) := by
  obtain ⟨_,_,_,k⟩ := d.calm
  have hg := k.pos
  have ht := k.temp
  filter_upwards [log_small (show 0 < g^2*(1024+g/T) by positivity)] with m hm
  intro c
  exact corners (d.state m c) (fun f hp => d.band m hm c hp)

theorem tiny {y n a e r : ℝ} (hn : 0 < n) (ha : 0 < a) (he : 0 < e)
    (hy : y ≤ a*n*r) (hr : r ≤ e/(2*a)*n) : y/n^2 < e := by
  have h := mul_le_mul_of_nonneg_left hr (mul_pos ha hn).le
  rw [show a*n*(e/(2*a)*n) = e*n^2/2 by field_simp] at h
  rw [div_lt_iff₀ (by positivity)]
  linarith only [hy,h,mul_pos he (sq_pos_of_pos hn)]

theorem Region.limit (d : Region g u T) (c : Bool) (f : ∀ m, Cube m → ℝ)
    (hf : ∀ m i, |f m i| ≤ 1) :
    Tendsto (fun m => gibbs (H (ordering _) (cubeJ m) g u) T c (M (f m)*M (f m)) /
      (Fintype.card (Cube m):ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨_,_,_,k⟩ := d.calm
  have hg := k.pos
  have ht := k.temp
  have ha : 0 < 6*(1024+g/T) := by positivity
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun m =>
    ha.trans_le (div_nonneg (nn (d.state _ _) _) (sq_nonneg _)),?_⟩
  intro e he
  filter_upwards [d.all,log_small (show 0 < e/(2*(6*(1024+g/T))) by positivity)] with m hm hr
  exact tiny (Cubic.volume m) ha he (hm c (f m) (hf m)) hr

end Fluctuation

end Kondo
