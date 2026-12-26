module

public import Kondo.WalkWidth
public import Kondo.CrossLaw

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

open Readout

def speed (K : V → V → ℝ) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) (g : ℝ) :=
  (value K-Infra.count K)/4 + offMoment K η ω / Fintype.card V +
    0.02606*exchangeErrorScale g

theorem lead (hk : ∀ i j, K i j = K j i) (hd : K = freeK J r)
    (hh : ∀ i, K i i = c) (hη : ∀ i, η i*η i = 1)
    (hc : ∀ i, degree (current K η ω) i = s) (hw : State ω) (i : V) :
    leading J η (fun y => zz ω y i) r i = c/4+s := by
  rw [← hc i,degree,leading]
  have he (j : V) : η i * η j * freeK J r j i * zz ω j i =
      (if i = j then c/4 else 0) + links (current K η ω) i j := by
    rw [← hd,hk j i]
    by_cases h : i = j
    · subst j
      simp [links,hη,hh,hw.zz_self]
      ring
    simp only [links,ite_eq_right h,current,zero_add,hw.spin_form.2.1 j i]
    ring
  simp only [he,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]

theorem sharp_dir [Nonempty V] {E : Type} [Nonempty E] [Fintype E] {next : V → E → V}
    (hj : Shell J next) (hg : 0 < g) (ho : Function.Injective o)
    (hη : ∀ i, η i*η i = 1) (hf : FiniteLaw (H o J g 0) η)
    (hw : Ground (H o J g 0) ω) (hi : Isotropic ω)
    (hd : K = freeK J (g/20)) (hK : Regular K (value K)) (hp : PointwiseExchange ω J η g)
    (f : V → ℝ) :
    dirichlet (H o J g 0) ω (M f) ≤ speed K η ω g *g^2 *∑ i, f i^2 := by
  have hr : ∀ i, degree K i = Infra.count K := by
    subst K
    exact regular hj hK.sym fun m => Mirror.cov_kernel m.site hj.refl hj.refl m.sq m.hop (by positivity)
  have hx : ∀ i, degree (current K η ω) i = offMoment K η ω / Fintype.card V := by
    subst K
    exact current_reg hj hf hw ho hη (by positivity)
  rw [hi.f_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hh := (abs_le.mp (hp i i)).1
  rw [Nat.cast_ofNat,lead hK.sym hd (hK.diagonal hr) hη hx hw.1.1 i] at hh
  unfold speed
  linear_combination (g*f i^2) * hh

end Diffusion

end Kondo
