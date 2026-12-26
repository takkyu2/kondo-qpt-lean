module

public import Kondo.TileSeam
public import Kondo.TileEnergy
public import Kondo.CubicGreen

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

def magnetic (m : ℕ) (g u h : ℝ) := H (ordering _) (cubeJ m) g u - h • M cubeColor

theorem magnetic_symm (m : ℕ) (g u h : ℝ) : (magnetic m g u h)ᵀ = magnetic m g u h := by
  rw [magnetic,transpose_sub,H_trans _ _ _ _ cube_symm,transpose_smul]
  simp only [M,Matrix.transpose_sum,transpose_smul,lift_transpose,z_trans]

def density (g u T h : ℝ) (m : ℕ) := free (magnetic m g u h) T/(Fintype.card (Cube m):ℝ)

theorem replication (hl : 4*n+6=l*(4*m+6)) (ht : 0 < T) (g u h : ℝ) :
    |density g u T h n - density g u T h m| ≤ 24 / ((4*m+6:ℕ):ℝ) := by
  let d := (Fintype.card (Blocks l):ℝ)
  have hn : 0 < d := by
    have hp : l ≠ 0 := by rintro rfl; simp at hl
    unfold d
    rw [block_size]
    positivity
  have hv : (Fintype.card (Cube n):ℝ) = d * (Fintype.card (Cube m):ℝ) := by
    rw [← Fintype.card_congr (tiling hl),Fintype.card_prod,Nat.cast_mul]
  have hi := perturbed cube_symm (hop_symm (tiling hl) cube_symm) cubeColor g u h ht
    (fun _ hf => seam hl hf)
  have hc := copied (tiling hl) (cubeJ m) cubeColor g u T h
  rw [tile_color] at hc
  dsimp only at hi
  rw [hc] at hi
  have hx : 0 < ((4*m+6:ℕ):ℝ) := by positivity
  rw [density,density,hv,Cubic.volume_eq]
  rw [show ∀ a b : ℝ, a/(d*((4*m+6:ℕ):ℝ)^3) - b/((4*m+6:ℕ):ℝ)^3 =
      (a-d*b)/(d*((4*m+6:ℕ):ℝ)^3) by intros; field_simp]
  rw [abs_div,abs_of_pos (by positivity : 0 < d*((4*m+6:ℕ):ℝ)^3),
    div_le_div_iff₀ (by positivity) hx]
  apply (mul_le_mul_of_nonneg_right hi hx.le).trans
  unfold d
  exact le_of_eq (by ring)

theorem both (ht : 0 < T) (g u h : ℝ) (m n : ℕ) :
    |density g u T h m - density g u T h n| ≤
      24 / ((4*m+6:ℕ):ℝ) + 24 / ((4*n+6:ℕ):ℝ) := by
  let r := 2*m*n+3*m+3*n+3
  have h₁ := replication (show 4*r+6=(2*n+3)*(4*m+6) by unfold r; ring) ht g u h
  have h₂ := replication (show 4*r+6=(2*m+3)*(4*n+6) by unfold r; ring) ht g u h
  rw [abs_sub_comm] at h₁
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end Tiling

end Kondo
