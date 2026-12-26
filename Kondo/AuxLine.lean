module

public import Kondo.AuxForce

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

open Resp

variable (L : Levels (H o J g u + B)) (T : ℝ)

theorem aux_line (ho : Function.Injective o) (h : Extra o η B b) (hg : 0 ≤ g) (hu : 0 ≤ u)
    {x y z : ℝ} (hp : Prices (L.equilibrium T) x y)
    (hz : 0 ≤ z) (hs : (x/2)^2 + (x/2+y)^2 ≤ z^2) :
    LineBound L (L.eqm T) o g u (g*x+u/2) (g*z+u/4+b) :=
  ⟨L.bound_sources _ ho hp hg hu,
    fun j t => L.aux_bound _ ho h j t (L.bound_spin _ ho hp hg hu j t hz hs J)⟩

theorem aux_crude (ho : Function.Injective o) (h : Extra o η B b) (hg : 0 ≤ g) (hu : 0 ≤ u) :
    LineBound L (L.eqm T) o g u (3*g/4+u/2) (g+u/4+b) := by
  have hw := aux_line L T ho h hg hu (L.crude T (h.plus _ _ _))
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  rwa [mul_one,show g * (3/4) = 3*g/4 by ring] at hw

theorem aux_sharp (ho : Function.Injective o) (h : Extra o η B b) (hg : 0 ≤ g) (hu : 0 ≤ u)
    {r : V → ℝ} {d m k : ℝ} (hd : Direct (L.equilibrium T) J η g u d m k r)
    (hr : ∀ i, r i ≤ 1/10000) :
    LineBound L (L.eqm T) o g u (g*(7/16)+u/2) (g*(519/1000)+u/4+b) := by
  have hv (i : V) : -(3/10000) ≤ L.equilibrium T (atSite i exchange) := by
    rw [(hd.2.1 i).2]
    linarith [(abs_le.mp (hd.1 i i)).1,hr i]
  have hq (i : V) : 1/2-2/10000 ≤ L.equilibrium T (Q i) := by
    linarith [abs_le.mp (hd.2.1 i).1,hr i]
  have hz (i : V) : -(1/10000) ≤ L.equilibrium T (atSite i (elZ * locZ)) := by
    rw [lift_mul]
    exact (neg_le_neg (hr i)).trans (abs_le.mp (hd.1 i i)).1
  exact aux_line L T ho h hg hu (L.improved T (h.plus _ _ _) hv hq hz)
    (by norm_num) (by norm_num)

end Kondo
