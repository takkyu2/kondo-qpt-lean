module

public import Kondo.CrossLaw
public import Kondo.WalkTests
public import Kondo.WalkKernel

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Diffusion

open Real Trinomial

variable {V : Type} [Fintype V] {J K : V → V → ℝ} {η f v w : V → ℝ}
  {T B P X Y : Matrix V V ℝ} {o : V → ℕ} {ω : Op V →ₗ[ℝ] ℝ}
  {a g C D ε k e r s t c : ℝ} {n m L : ℕ} {i j : V}

def penalty (g a : ℝ) := 0.02606 * exchangeErrorScale g + 5.83*a^2

theorem align (hη : ∀ i, η i * η i = 1) (hk : ∀ i j, K i j = K j i)
    (hd : K = freeK J r) (i j : V) :
    (Matrix.of K * spin η ω) i j = η i*η j*leading J η (fun y => zz ω y j) r i := by
  simp only [Matrix.mul_apply,spin,Matrix.of_apply,leading,Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← hd,hk i y]
  linear_combination -(η j*η y*K y i*zz ω y j) * hη i

theorem fit_eq {x f s u z : ℝ} (hg : 0 < g) (ha : 0 ≤ a)
    (hu : |u| = 1) (hz : 0 ≤ u*z) (hz' : u*z ≤ 1/4)
    (hm : |f + g*s| ≤ 0.02606*g*exchangeErrorScale g)
    (hx : |x-(f+a*g/8*z)| ≤ 5.83*g*a^2) :
    -penalty g a - a/32 ≤ g⁻¹*(-u*x) - u*s ∧ g⁻¹*(-u*x) - u*s ≤ penalty g a := by
  have h (v b : ℝ) (h : |v| ≤ b) : -b ≤ u*v ∧ u*v ≤ b :=
    abs_le.mp (by rwa [abs_mul,hu,one_mul])
  have h1 := h _ _ hm
  have h2 := h _ _ hx
  have h3 := mul_le_mul_of_nonneg_left hz' (show 0 ≤ a*g by positivity)
  have h4 : 0 ≤ a*g*(u*z) := by positivity
  unfold penalty
  constructor <;> field_simp <;> linarith only [h1,h2,h3,h4]

theorem fit (hg : 0 < g) (ha : 0 < a) (hl : a ≤ 1/256)
    (hj : ∀ i j, J i j = J j i) (hη : ∀ i, η i*η i = 1)
    (hw : State ω) (hs : ∀ i j, 0 ≤ η i*η j*zz ω i j)
    (h : MixedLaw o J η g C 5.83 ω) (i j : V) :
    let X := scaled (H o J g 0) o a g η ω
    let Z := Matrix.of (freeK J (g/20))*spin η ω
    (-penalty g a - a/32 ≤ X i j - Z i j ∧ X i j - Z i j ≤ penalty g a) := by
  have hu : |η i*η j| = 1 := by
    have hq : (η i*η j)^2 = 1 := by rw [mul_pow,sq,sq,hη,hη,one_mul]
    nlinarith [sq_abs (η i*η j),abs_nonneg (η i*η j)]
  have he : η i*η j * zz ω i j ≤ 1/4 := by
    rw [← abs_of_nonneg (hs i j),abs_mul,hu,one_mul]
    exact hw.zz_abs _ _
  dsimp only [scaled,signal,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
  rw [align hη (DOS.kernel_symmetric hj _) rfl]
  have hx := h.1 i j
  have hy := h.2.2.2 a ha.le (by rw [Nat.cast_ofNat]; exact hl) i j
  simp only [Nat.cast_ofNat] at hx hy
  exact fit_eq hg ha.le hu (hs i j) he hx hy

end Diffusion

end Kondo
