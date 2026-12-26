module

public import Kondo.RotateLeg

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {T b d m : ℝ}

variable {η : V → ℝ} {k : ℝ}

def Direct (ω : Op V →ₗ[ℝ] ℝ) (J : V → V → ℝ) (η : V → ℝ)
    (g u d m k : ℝ) (r : V → ℝ) : Prop :=
  (∀ i j, |crossed ω i j| ≤ r i) ∧
  (∀ i, |ω (Q i) - 1/((2:ℕ):ℝ)| ≤ ((2:ℕ):ℝ)*r i ∧ ω (atSite i exchange) = ((3:ℕ):ℝ)*crossed ω i i) ∧
  ∀ i j, |crossed ω i j + g * leading J η (fun y => zz ω y j) d i| ≤
    lossR J d m k i + g * Real.sqrt ((2:ℕ):ℝ) * r j * kernelNorm J d i +
      ((2:ℕ):ℝ)*u * ∑ y, freeK J d y i * r y

theorem strip_drive (ω : Op V →ₗ[ℝ] ℝ) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hu : 0 ≤ u) (hd : 0 < d) (i j : V)
    (g : ℝ) {r : V → ℝ} (hz : ∀ y, |crossed ω y j| ≤ r y) :
    |g * leading J η (fun y => zz ω y j) d i -
      leading J η (spinDrive ω g u j) d i| ≤ 2*u * ∑ y, freeK J d y i * r y := by
  have hη (x : V) : |η x| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,sq,hp.1,one_pow]
  unfold leading
  rw [Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  have hk := (cutoff_kernel hj hp hd).2.1 y i
  rw [spinDrive,Nat.cast_ofNat]
  have he : g * (η i * η y * freeK J d y i * zz ω y j) -
      η i * η y * freeK J d y i * (g * zz ω y j - 2*u * crossed ω y j) =
      2*u * (η i * η y * freeK J d y i * crossed ω y j) := by ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*u),abs_mul,abs_mul,abs_mul,hη,hη,
    abs_of_nonneg hk,one_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hz y) hk) (by positivity)

theorem Levels.direct (L : Levels A) (E : Levels (oneBody J)) (ρ : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (he : Eom A o J g u) (hs : total V plus * A = A * total V plus)
    (hq : weighted η pairUp * A = A * weighted η pairUp)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 ≤ T) (hd : 0 < d) (htd : T ≤ d/2)
    (hb : 0 ≤ b) (hbt : 2*b*T ≤ 1) (hl : LineBound L (L.eqm T) o g u m k) :
    Direct (L.equilibrium T) J η g u d m k (legLoss E b ρ m) := by
  have hz := fun i j => L.leg_z E ho hj he hs ht hb hbt ρ i j hl.1
  refine ⟨hz,fun i => ⟨L.leg_q E ho hj he hs hp hq ht hb hbt ρ i hl.1,
    L.local_isotropic T hs i⟩,?_⟩
  intro i j
  have ha := L.response ho hj hp hd ht htd he hs hl i j
  have h1 := strip_drive _ hj hp hu hd i j g (fun y => hz y j)
  have h2 := L.patch_estimate E ho hj he hg ht hb hbt ρ j hl.1
  have hn : 0 ≤ kernelNorm J d i :=
    sum_nonneg fun y _ => (cutoff_kernel hj hp hd).2.1 y i
  have h3 := (abs_add_le _ _).trans (add_le_add (ha.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h2 hn))) h1)
  rw [add_assoc,add_comm (leading _ _ (spinDrive _ _ _ _) _ _),sub_add_cancel] at h3
  exact h3

end Kondo
