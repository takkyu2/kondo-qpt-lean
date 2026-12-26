module

public import Kondo.GateLeg

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {T b d m : ℝ}

namespace Levels

variable (L : Levels A) (w : Weights (Config V))

def rays (X : V → Op V) : Matrix (Config V × Config V) V ℝ :=
  Matrix.of fun i j => L.amp w (X j) i

theorem rays_eq (hj : ∀ i j, J i j = J j i) (he : Eom A o J g u) (t : Bool) :
    diagonal L.freq * L.rays w (electrons o t) =
      L.rays w (electrons o t) * oneBody J + L.rays w (sources o g u t) := by
  ext i j
  have h := congrArg (fun M : Matrix (Config V × Config V) V ℂ => M i j) (L.on_c w hj he t)
  simp only [gen,diagonal_mul] at h
  rw [diagonal_mul]
  simp only [Matrix.add_apply,Matrix.neg_apply,Matrix.mul_apply,
    hopping,Matrix.of_apply,cols_apply] at h
  apply Complex.ofReal_injective
  simpa only [rays,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply,oneBody,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum,mul_neg,Finset.sum_neg_distrib,
    Complex.ofReal_neg] using h

theorem one_sided (E : Levels (oneBody J))
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (he : Eom A o J g u)
    (ht : 0 ≤ T) (hb : 0 ≤ b) (hbt : 2*b*T ≤ 1) (d : ℝ) (j : V) (t : Bool)
    (hw : Bound (L.cols (L.eqm T) (sources o g u t)) m)
    (X : Op V) (hx : ∀ i, L.equilibrium T (anti Xᵀ (c o i t)) = 0) :
    |L.equilibrium T (Xᵀ * c o j t)| ≤
      Real.sqrt 2 * size (L.amp (L.eqm T) X) * legLoss E b d m j := by
  rw [← equal_time]
  refine band_error E (ν := L.freq) (m := m) (T := T) (C := L.rays (L.eqm T) (electrons o t))
    (W := L.rays (L.eqm T) (sources o g u t)) (L.c_bound (L.eqm T) ho t) hw
    (L.rays_eq (L.eqm T) hj he t) ht hb hbt d j (L.amp (L.eqm T) X) ?_
  intro i
  exact (L.amp_anti (L.eqm T) X (c o i t)).trans (hx i)

theorem size_anti (X : Op V) :
    size (L.amp w X)^2 = L.avg w (anti Xᵀ X) := by
  rw [← dot_sq]
  exact L.amp_anti w X X

end Levels

end Kondo
