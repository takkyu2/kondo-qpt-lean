module

public import Kondo.WalkFit
public import Kondo.WalkBound
public import Kondo.WalkRate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Diffusion

open Real Trinomial

variable {V : Type} [Fintype V] [dv : DecidableEq V] {J K : V → V → ℝ} {η f v w : V → ℝ}
  {T B P X Y : Matrix V V ℝ} {o : V → ℕ} {ω : Op V →ₗ[ℝ] ℝ}
  {a g C D ε k e r s t c : ℝ} {n m L : ℕ} {i j : V}

def elapsed (K : V → V → ℝ) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) (g a : ℝ) :=
  price a (max 0 (speed K η ω g))

def corr (T : Matrix V V ℝ) (K : V → V → ℝ) (η : V → ℝ)
    (ω : Op V →ₗ[ℝ] ℝ) (n : ℕ) :=
  monitor T (normal K (value K) * spin η ω * normal K (value K)) (2*n)


theorem estimate [Nonempty V] {E : Type} [Fintype E] [Nonempty E] {next : V → E → V}
    (h : Graph J η T) (hj : Shell J next) (hg : 0 < g) (ha : 0 < a) (ht : a ≤ 1/256)
    (ho : Function.Injective o) (hf : FiniteLaw (H o J g 0) η)
    (hw : Ground (H o J g 0) ω) (hi : Isotropic ω)
    (hu : MixedLaw o J η g C 5.83 ω) (hd : 0 < Infra.count (freeK J (g/20)))
    (hε : 0 < ε) (hm : 1 < m) (hn : m ≤ n) (hr : ∀ i ≤ n, Return T i)
    (hs : ∀ l ≤ n, Slab.localMixed o J η (H o J g 0) a (size l) ((g*ε)^2) ω) :
    let K := freeK J (g/20)
    value K*(corr T K η ω m - corr T K η ω n) ≤
      elapsed K η ω g a * remainder m + (((n-m:ℕ):ℝ)+2)*ε/2 + 2*penalty g a + a/32 := by
  have he := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i = j))
  subst dv
  let K := freeK J (g/20)
  have hK := regulate hj (by positivity : 0 < g/20) hd
  have hc := sharp_dir hj hg ho h.sign hf hw hi rfl hK hu.1
  have hp (f : V → ℝ) :
      dirichlet (H o J g 0) ω (M f) ≤ max 0 (speed K η ω g)*g^2 *∑ i, f i^2 :=
    (hc f).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (sq_nonneg _)) (by positivity))
  have hx := fit hg ha ht hj.refl h.sign hw.1.1
    (fun i j => ((hf.2 _ hw).2 i j).1.le) hu
  have hh := sandwich h hm hn hK.prob (show 0 ≤ elapsed K η ω g a
    from Real.sqrt_nonneg _) hr
    (fun i hit => h.tested ha hg (le_max_left _ _) hε hp (hs i hit)) hx
  rw [rescale hK,rescale hK,← mul_sub] at hh
  exact hh

end Diffusion

end Kondo
