module

public import Kondo.PairCoeff
public import Kondo.PairBound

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

def boxRule (L : ℕ) (g a k ε : ℝ) (ω : Op (Honey L) →ₗ[ℝ] ℝ) :=
  Slab.localMixed (ordering _) (honeyJ L) honeyColor (H (ordering _) (honeyJ L) g 0) a k ε ω

theorem short_def (L : ℕ) (g a : ℝ) :
    Z L g a = fun i => (8/(a*g)) • (Y L g (2*a) i - Y L g a i) := by
  funext i
  simp [Z,Y,shortSpin]

theorem short_est (α : I → ℝ) (β : D → ℝ)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (he : ∀ s i, hop d (p (s,i)) = p (!s,i))
    (hg : 0 < g) (ha : 0 < a) (hl : a ≤ 1/512)
    (hh : boxRule L g a (size α β) ε ω) (hh' : boxRule L g (2*a) (size α β) ε ω)
    (hd : TimeBound (ordering _) (honeyJ L) ω g a 1260 605250) :
    combine p q α β (mixed (Z L g a) ω) ^ 2 ≤
      (amp a)^2 * (∑ i, (α i)^2) * (∑ j, (β j)^2) + (256/(a*g)^2)*ε := by
  have h1 := charge α β hp hq he ha hh hd.2.1
  have h2 := charge α β hp hq he (by positivity : 0 < 2*a) hh' hd.2.1
  rw [short_def,combine_sub,mul_assoc ((amp a)^2)]
  rw [mul_assoc (_*g^2)] at h1 h2
  exact combine_cost hg ha hl (by positivity) h2 h1

theorem late (hg : 0 < g) (hg' : g ≤ 1) (ha : 0 < a) (hl : a ≤ 1/512)
    (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ ω, Ground (H (ordering _) (honeyJ L) g 0) ω →
      TimeBound (ordering _) (honeyJ L) ω g a 1260 605250 ∧
      boxRule L g a k ε ω ∧ boxRule L g (2*a) k ε ω := by
  have hb : 3*g/4+0/2 ≤ 1 := by linarith
  obtain ⟨N,hN⟩ := honey_mixed g 0 a k ε hg le_rfl hb ha (by linarith) hk he
  obtain ⟨M,hM⟩ := honey_mixed g 0 (2*a) k ε hg le_rfl hb (by positivity) (by linarith) hk he
  obtain ⟨U,hU⟩ := exists_nat_gt (1/g)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,eventually_ge_atTop U]
    with L h1 h2 h3 ω hw
  have hu : 1 ≤ ((L:ℝ)+3)*g := by
    rw [← div_le_iff₀ hg]
    exact hU.le.trans ((Nat.cast_le.mpr h3).trans (le_add_of_nonneg_right (by norm_num)))
  exact ⟨honey_time L g a hg hg' hu ha hl ω hw,hN L h1 _ hw,hM L h2 _ hw⟩

end Pairing

end Kondo
