module

public import Kondo.TileDensity
public import Kondo.DemandField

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

def moment (g u T h : ℝ) (m : ℕ) :=
  gibbs (magnetic m g u h) T false (M cubeColor)/(Fintype.card (Cube m):ℝ)

theorem moment_bound (ht : 0 < T) (g u h : ℝ) (m : ℕ) :
    |moment g u T h m| ≤ 1/2 := by
  have hn := Cubic.volume m
  have hw := FilterSpin.grand_state (magnetic_symm m g u h) ht
  have he := OrderingField.value_bound (cube_bip m).1
  have hu := OrderingField.diag_le hw (fun x => (abs_le.mp (he x)).2)
  have hl := OrderingField.diag_le hw (fun x => (abs_le.mp (he x)).1)
  rw [OrderingField.diag_const hw,← Readout.diag_M] at hu hl
  rw [moment,abs_div,abs_of_pos hn,div_le_iff₀ hn,abs_le]
  constructor <;> linarith only [hu,hl]

theorem moment_zero (g u T : ℝ) (m : ℕ) : moment g u T 0 m = 0 := by
  simp only [moment,magnetic,zero_smul,sub_zero,OrderingField.iso_zero
    (thermal_rotation _ _ _ _ _ _),zero_div]

theorem compare_field (ht : 0 < T) (g u s h : ℝ) (m : ℕ) :
    density g u T s m ≤ density g u T h m + (h-s) * moment g u T h m := by
  have hh := tangent (magnetic_symm m g u h) (magnetic_symm m g u s) ht
  have he : magnetic m g u s - magnetic m g u h = (h-s) • M cubeColor := by
    rw [magnetic,magnetic,sub_sub_sub_cancel_left,sub_smul]
  rw [he,map_smul,smul_eq_mul] at hh
  simp only [density,moment,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hh (Cubic.volume m).le

theorem monotone (ht : 0 < T) (g u : ℝ) {s : ℝ} (hs : 0 < s) (hh : s ≤ h) (m : ℕ) :
    (density g u T 0 m-density g u T s m)/s ≤
      (density g u T 0 m-density g u T h m)/h := by
  have he := mul_le_mul_of_nonneg_left (compare_field ht g u 0 s m) (sub_nonneg.mpr hh)
  have hv := mul_le_mul_of_nonneg_left (compare_field ht g u h s m) hs.le
  rw [div_le_div_iff₀ hs (hs.trans_le hh)]
  linarith only [he,hv]

end Tiling

end Kondo
