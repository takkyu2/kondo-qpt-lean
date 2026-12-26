module

public import Kondo.ColdApprox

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

theorem shift_fit [dv : DecidableEq V] (hg : 0 < g) (ha : 0 < a) (hl : a ≤ 1/256)
    (hj : ∀ i j, J i j = J j i) (hp : ∀ i, η i * η i = 1)
    (h : MixedLaw o J η g 0.094 11.6 ω) (i j : V) :
    let X := scaled (H o J g 0) o a g η ω
    let Y := Matrix.of (freeK J (g/20)) - (a/8) • (1 : Matrix V V ℝ)
    |X i j - (Y * spin η ω) i j| ≤ err g a := by
  intro X Y
  unfold Y
  rw [sub_mul,smul_mul_assoc,one_mul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i = j))
  subst dv
  exact pointwise hg ha hl hj hp h i j

end Cold

end Kondo
