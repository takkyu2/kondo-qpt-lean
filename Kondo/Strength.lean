module

public import Kondo.ForceBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {s : ℝ}

open Resp

namespace Levels

variable (L : Levels A) (w : Weights (Config V)) {a b : ℝ}

theorem bound_sources (ho : Function.Injective o) (h : Prices (L.avg w) a b)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (t : Bool) :
    Bound (L.cols w (sources o g u t)) (g*a+u/2) := by
  have he : sources o g u t = fun i =>
      g • oddLine o (Kforce t) i + u • oddLine o (hubForce t) i := funext (force_sum _ _ _ _)
  rw [he,cols_add]
  have hh := (L.bound_scaled w (L.bound_k w ho h t) hg).add
    (L.bound_scaled w (L.bound_hub w ho t) hu)
  rwa [show u * (1/2) = u/2 by ring] at hh

theorem bound_spin (ho : Function.Injective o) (h : Prices (L.avg w) a b)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (j : V) (t : Bool) {k : ℝ}
    (hk : 0 ≤ k) (hs : (a/2)^2+(a/2+b)^2 ≤ k^2) (J : V → V → ℝ) :
    Bound (L.cols w (spinSource (H o J g u) o g u j t)) (g*k+u/4) := by
  have he : spinSource (H o J g u) o g u j t = fun i =>
      g • spinK o j t i + u • (atSite j locZ * oddLine o (hubForce t) i) :=
    funext (spin_sum _ _ _ _ _ _)
  rw [he,cols_add]
  have hh := (L.bound_scaled w (L.bound_sk w ho h j t hk hs) hg).add
    (L.bound_scaled w (L.bound_hub_line w ho j t) hu)
  rwa [show u * (1/4) = u/4 by ring] at hh

end Levels

def LineBound (L : Levels A) (w : Weights (Config V)) (o : V → ℕ) (g u m k : ℝ) : Prop :=
  (∀ t, Bound (L.cols w (sources o g u t)) m) ∧
    ∀ j t, Bound (L.cols w (spinSource A o g u j t)) k

variable (L : Levels (H o J g u)) (T : ℝ)

theorem line_norm (ho : Function.Injective o) (hg : 0 ≤ g) (hu : 0 ≤ u) :
    LineBound L (L.eqm T) o g u (3*g/4+u/2) (g+u/4) := by
  have h := L.crude T (plus_H o J g u)
  constructor
  · intro t
    rw [show 3*g/4 = g*(3/4) by ring]
    exact L.bound_sources _ ho h hg hu t
  intro j t
  simpa only [mul_one] using
    L.bound_spin _ ho h hg hu j t (by norm_num : (0:ℝ) ≤ 1) (by norm_num) J

theorem line_sharp (ho : Function.Injective o) (hg : 0 ≤ g) (hu : 0 ≤ u)
    (hv : ∀ i, -(3/10000) ≤ L.equilibrium T (atSite i exchange))
    (hq : ∀ i, 1/2-2/10000 ≤ L.equilibrium T (Q i))
    (hz : ∀ i, -(1/10000) ≤ L.equilibrium T (atSite i (elZ * locZ))) :
    LineBound L (L.eqm T) o g u (g*(7/16)+u/2) (g*(519/1000)+u/4) := by
  have h := L.improved T (plus_H o J g u) hv hq hz
  exact ⟨L.bound_sources _ ho h hg hu,
    fun j t => L.bound_spin _ ho h hg hu j t (by norm_num) (by norm_num) J⟩

end Kondo
