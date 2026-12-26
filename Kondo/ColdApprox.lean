module

public import Kondo.WalkFit
public import Kondo.CrossLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cold

open Diffusion

variable {V : Type} [Fintype V] {o : V → ℕ} {J K P : V → V → ℝ} {η q w f : V → ℝ}
  {A B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {X Y : Matrix V V ℝ}
  {a b c d s r z g T : ℝ}

def err (g a : ℝ) := 0.02606*exchangeErrorScale g + 11.6*a^2

theorem approx (hg : 0 < g) (hu : |s| = 1)
    (h : |b + g*c| ≤ 0.02606*g*exchangeErrorScale g)
    (hy : |z-(b+a*g/8*d)| ≤ 11.6*g*a^2) :
    |g⁻¹ * (-(s)*z) - (s*c-a/8*(s*d))| ≤ err g a := by
  have he : g⁻¹ * (-s*z) - (s*c-a/8*(s*d)) =
      -s * ((z-(b+a*g/8*d)) + (b+g*c))/g := by field_simp; ring
  rw [he,abs_div,abs_mul,abs_neg,hu,one_mul,abs_of_pos hg,div_le_iff₀ hg]
  apply (abs_add_le _ _).trans
  unfold err
  linarith only [h,hy]

theorem pointwise (hg : 0 < g) (ha : 0 < a) (hl : a ≤ 1/256)
    (hj : ∀ i j, J i j = J j i) (hp : ∀ i, η i * η i = 1)
    (h : MixedLaw o J η g 0.094 11.6 ω) (i j : V) :
    let X := scaled (H o J g 0) o a g η ω
    let W := spin η ω
    |X i j - ((Matrix.of (freeK J (g/20))*W) i j - a/8*W i j)| ≤ err g a := by
  have hu : |η i*η j| = 1 := by
    have hq : (η i*η j)^2 = 1 := by rw [mul_pow,sq,sq,hp,hp,one_mul]
    nlinarith [sq_abs (η i*η j),abs_nonneg (η i*η j)]
  dsimp only [scaled,signal,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
  rw [align hp (DOS.kernel_symmetric hj _) rfl]
  have hx := h.1 i j
  have hy := h.2.2.2 a ha.le (by rw [Nat.cast_ofNat]; exact hl) i j
  simp only [Nat.cast_ofNat] at hx hy
  exact approx hg hu hx hy

end Cold

end Kondo
