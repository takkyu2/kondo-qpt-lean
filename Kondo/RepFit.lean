module

public import Kondo.RepApprox

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Rep

open Kondo.Flow

open DOS Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

open Diffusion

theorem Region.fit [dv : DecidableEq V] (h : Region J g u ℓ) (ho : Function.Injective o)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hd : ∀ i, J i i = 0) (hw : ∀ i, ∑ j, |J i j| ≤ 6)
    (ht : 0 < T) (ht' : T ≤ g/40) (ha : 0 < a) (hl : a ≤ 1/1400) (i j : V) :
    let ω := gibbs (H o J g u) T false
    let X := scaled (H o J g u) o a g η ω
    let Y := Matrix.of (freeK J (g/20)) - (a/8) • (1 : Matrix V V ℝ)
    |X i j - (Y * spin η ω) i j| ≤ 0.00000592 := by
  intro ω X Y
  unfold Y
  rw [sub_mul,smul_mul_assoc,one_mul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  have hi := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i = j))
  subst dv
  have hg := h.pos
  have hu : |η i*η j| = 1 := by
    have hq : (η i*η j)^2 = 1 := by rw [mul_pow,sq,sq,hp.1,hp.1,one_mul]
    nlinarith [sq_abs (η i*η j),abs_nonneg (η i*η j)]
  dsimp only [X,scaled,signal,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
  rw [align hp.1 (DOS.kernel_symmetric hj _) rfl]
  obtain ⟨hm,_,hx⟩ := h.mixed ho hj hp ht ht'
  obtain ⟨hq,hv⟩ := fee hg h.u0 h.u8 ha.le hl
  have he := Slab.mixed_slope ho hj hd (by norm_num) hw hg h.u0 (r := 12.1)
    (by linarith only [h.u8,h.small_g]) ha.le hq hm.1 j (by positivity : 0 ≤ 0.094*g)
    (hm.2.1 j) (hm.2.2 j) i
  exact combine hg hu ha.le hl h.u0 (by linarith only [h.u8,h.small_g]) (hm.diag i j)
    (hx i j) (he.trans hv)

end Rep

end Kondo
