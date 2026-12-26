module

public import Kondo.Unif2

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

namespace Plane

variable {d f : Pt → ℝ} {K : ℝ}

theorem sq_sub (x y c : ℝ) (hx : x^2 ≤ c) (hy : y^2 ≤ c) : (x-y)^2 ≤ 4*c := by
  nlinarith [sq_nonneg (x+y)]

theorem Test.sub (h : Test d K) (g : Test f K) :
    Test (fun x => d x - f x) (2*K) := by
  intro x s t a b
  simp only [mul_sub,sum_sub_distrib]
  exact (sq_sub _ _ _ (h x s t a b) (g x s t a b)).trans_eq (by ring)

theorem Test.mid (h : Test d K) (g : Test f K) :
    Test (fun x => (d x + f x)/2) K := by
  intro x s t a b
  simp only [← mul_div_assoc,← Finset.sum_div,mul_add,sum_add_distrib]
  have hh (u v c : ℝ) (hu : u^2 ≤ c) (hv : v^2 ≤ c) : ((u+v)/2)^2 ≤ c := by
    nlinarith [sq_nonneg (u-v)]
  exact hh _ _ _ (h x s t a b) (g x s t a b)

theorem Test.shift (h : Test d K) (z : Pt) : Test (fun y => d (y+z)) K := by
  intro x s t a b
  have he (i j : Pt) : x + i - j + z = x + z + i - j := by abel
  simp only [he]
  exact h _ _ _ _ _

theorem Grad.mid (h : Grad d K) (g : Grad f K) :
    Grad (fun x => (d x + f x)/2) K := by
  refine ⟨h.1,fun a => ?_⟩
  have he : (fun x => (d (x+unitStep a) + f (x+unitStep a))/2 - (d x + f x)/2) =
      (fun x => ((d (x+unitStep a) - d x) + (f (x+unitStep a) - f x))/2) := by
    funext
    ring
  rw [he]
  exact (h.2 a).mid (g.2 a)

abbrev Table := Bool → Bool → Pt → ℝ

/-- One vertical and two displaced honeycomb edge tests per second
sublattice. The two colours enter with opposite staggered signs. -/
def Edges (Z : Table) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ t, Test (fun x => Z false t x - Z true t x) K ∧
    ∀ a, Test (fun x => Z false t (x+unitStep a) - Z true t x) K

variable {Z : Table}

theorem Edges.each (h : Edges Z K) (s t : Bool) : Grad (Z s t) (2*K) := by
  refine ⟨mul_nonneg (by norm_num) h.1,fun a => ?_⟩
  obtain ⟨h0,h1⟩ := h.2 t
  cases s
  · simpa only [sub_sub_sub_cancel_right] using (h1 a).sub h0
  simpa only [sub_sub_sub_cancel_left] using (h1 a).sub (h0.shift (unitStep a))

def mix (Z : Table) (x : Pt) : ℝ :=
  ((Z false false x + Z false true x)/2 + (Z true false x + Z true true x)/2)/2

theorem Edges.mix (h : Edges Z K) : Grad (Plane.mix Z) (2*K) :=
  ((h.each false false).mid (h.each false true)).mid
    ((h.each true false).mid (h.each true true))

def Close (X Z : Table) (ε : ℝ) : Prop :=
  ∀ s t x, |X s t x - Z s t x| ≤ ε

theorem Close.mix {X : Table} {ε : ℝ} (h : Close X Z ε) (x : Pt) :
    |Plane.mix X x - Plane.mix Z x| ≤ ε := by
  unfold Plane.mix
  have hh (s t : Bool) := abs_le.mp (h s t x)
  rw [abs_le]
  constructor <;> linarith [hh false false,hh false true,hh true false,hh true true]

end Plane

end Kondo
