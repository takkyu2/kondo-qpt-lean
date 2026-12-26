module

public import Kondo.PairSample
public import Kondo.PairSums
public import Kondo.UnifSpin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pairing

open Plane

variable {L : ℕ} {g u a k ε : ℝ} {d : Axis}
  {I D V : Type} [Fintype I] [Fintype D] [Fintype V] {p : I → V} {q : D → V}

variable {p : Bool × I → Honey L} {q : D → Honey L} {ω : Op (Honey L) →ₗ[ℝ] ℝ}

def Y (L : ℕ) (g a : ℝ) := Slab.slab (H (ordering _) (honeyJ L) g 0) (ordering _) a

def Z (L : ℕ) (g a : ℝ) := shortSpin (H (ordering _) (honeyJ L) g 0) (ordering _) g 0 a

theorem energy (α : I → ℝ) (β : D → ℝ)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (he : ∀ s i, hop d (p (s,i)) = p (!s,i))
    (hh : Slab.localMixed (ordering _) (honeyJ L) honeyColor
      (H (ordering _) (honeyJ L) g 0) a (size α β) ε ω) :
    combine p q α β (mixed (Y L g a) ω) ^ 2 ≤
      Probe.rate a * (2 * ∑ i, (α i)^2) *
        (a*dirichlet (H (ordering _) (honeyJ L) g 0) ω (M (stamp q β))) + ε := by
  have hu := Probe.local_iff.mp hh _ _ _ (sample α β hp hq he)
  rw [source,cost,bundle_sum hp _ (fun x => x^2) (by norm_num),Pulse.plane,combine_eq] at hu
  exact hu

theorem charge (α : I → ℝ) (β : D → ℝ)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (he : ∀ s i, hop d (p (s,i)) = p (!s,i)) (ha : 0 < a)
    (hh : Slab.localMixed (ordering _) (honeyJ L) honeyColor
      (H (ordering _) (honeyJ L) g 0) a (size α β) ε ω)
    (hd : ∀ f, dirichlet (H (ordering _) (honeyJ L) g 0) ω (M f) ≤ 1260*g^2*∑ i, f i^2) :
    combine p q α β (mixed (Y L g a) ω) ^ 2 ≤
      2520*a*Probe.rate a*g^2 * (∑ i, (α i)^2) * (∑ j, (β j)^2) + ε := by
  have ht := hd (stamp q β)
  rw [stamp_apply hq _ (fun x => x^2) (by norm_num)] at ht
  have hu := energy α β hp hq he hh
  have hr : 0 < Probe.rate a := by unfold Probe.rate; positivity
  have hx := mul_le_mul_of_nonneg_left ht (show 0 ≤ Probe.rate a * (2 * ∑ i, (α i)^2) * a by positivity)
  linarith only [hu,hx]

end Pairing

end Kondo
