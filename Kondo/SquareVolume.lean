module

public import Kondo.SquarePrice
public import Kondo.SquareEntropy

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

open Tiling

theorem Region.response (d : Region g u T) (hh : 0 < h) (hl : h ≤ 2^23*g*T)
    (m : ℕ) :
    moment g u T h m ≤ 256*h/T ∧
      (free (H (ordering _) (cubeJ m) g u) T - free (magnetic m g u h) T) ≤
        (256*h/T)*h*(Fintype.card (Cube m):ℝ) := by
  obtain ⟨σ,δ,hδ,k⟩ := d.calm
  have he : h ≤ δ*T/128 := by
    linarith only [hl,mul_le_mul_of_nonneg_right hδ k.temp.le]
  refine ⟨k.moment hh he m,?_⟩
  have hv := k.pressure hh he m
  simp only [Tiling.density,magnetic,zero_smul,sub_zero,← sub_div] at hv
  exact (div_le_iff₀ (Cubic.volume m)).mp hv

theorem volume_calc {Y F D n T a : ℝ} (ha : 0 < a) (ht : 0 < T) (hn : 0 < n)
    (hx : F ≤ 768*a * (3*T*a)*n) (hv : D ≤ 10*T*n)
    (hw : (1.95*a*(3*T*a)-3.1*T*a^2)*Y ≤ 9/8*F + a^2*D) : Y ≤ 1024*n := by
  apply le_of_mul_le_mul_left _ (show 0 < T*a^2 by positivity)
  linarith only [hw,hx,mul_le_mul_of_nonneg_left hv (sq_nonneg a),
    mul_nonneg (mul_nonneg ht.le (sq_nonneg a)) hn.le]

theorem box (ha : Aᵀ = A) (ht : 0 < T) (hg : 0 < g)
    (hi : Isotropic (gibbs A T false)) (hp : ∀ i, η i*η i = 1)
    (hn : 0 < (Fintype.card V:ℝ))
    (hv : dirichlet A (gibbs A T false) (M η) ≤ 10*T*(Fintype.card V:ℝ))
    (hx : ∀ h, 0 < h → h ≤ 2^23*g*T →
      free A T - free (A-h • M η) T ≤ (256*h/T)*h*(Fintype.card V:ℝ)) :
    gibbs A T false (M η*M η) ≤ 1024*(Fintype.card V:ℝ) := by
  let n : ℝ := Fintype.card V
  let a : ℝ := min (g/3) (1/10/n)
  have h0 : 0 < n := hn
  have had : 0 < a := by unfold a; positivity
  have he : a * (Fintype.card V:ℝ) ≤ 1/10 :=
    (le_div_iff₀ hn).mp (min_le_right _ _)
  have hh : 3*T*a ≤ 2^23*g*T := by
    linarith only [mul_le_mul_of_nonneg_left (show a ≤ g/3 from min_le_left _ _) ht.le,
      mul_pos hg ht]
  have hx' := hx _ (by positivity) hh
  rw [show 256*(3*T*a)/T = 768*a by field_simp;ring] at hx'
  have hw := measure ha ht hi hp had.le he (show 0 ≤ 3*T*a by positivity)
  dsimp only at hw
  exact volume_calc had ht hn hx' hv hw

theorem Region.grand (d : Region g u T) (m : ℕ) [dv : DecidableEq (Cube m)]
    {f : Cube m → ℝ} (hp : ∀ i, f i*f i = 1) :
    let A := H (ordering _) (cubeJ m) g u
    gibbs A T false (M f*M f) ≤ 1024*(Fintype.card (Cube m):ℝ) := by
  have he := Subsingleton.elim dv (fun i j : Cube m => Classical.propDecidable (i=j))
  subst dv
  obtain ⟨σ,δ,_,k⟩ := d.calm
  have hv := d.energy hp
  dsimp only at hv

  dsimp only
  exact box (H_trans (ordering _) (cubeJ m) g u cube_symm) k.temp k.pos
    (thermal_rotation _ _ _ _ _ _) hp (Cubic.volume m) hv (fun _ => d.field hp)

end Fluctuation

end Kondo
