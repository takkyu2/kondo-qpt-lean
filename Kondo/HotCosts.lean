module

public import Kondo.HotLocal
public import Kondo.HotBias

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

open Growth Slab

structure Mild (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) : Prop where
  inj : Function.Injective o
  sym : ∀ i j, J i j = J j i
  diag : ∀ i, J i i = 0
  row : ∀ i, ∑ j, |J i j| ≤ 6
  g0 : 0 ≤ g
  u0 : 0 ≤ u
  small : 3*g/4+u/2 ≤ 1

theorem Mild.cost (l : Mild o J g u) : LocalCost o (H o J g u) 13 :=
  bare l.inj l.sym l.diag (by norm_num : (0:ℝ) ≤ 6) l.row l.g0 l.u0
    (by linarith [l.small])

theorem Mild.step (l : Mild o J g u) {p : Bool} {a b : ℝ}
    (hx : Confined o R X) (hp : GradedOn o R p X) (hc : Cap X a)
    (F : Op V →ₗ[ℝ] ℝ) (hb : 0 ≤ b)
    (hf : ∀ (S : Finset V) (Y : Op V) (w : ℝ), S.card ≤ R.card+1 →
      Confined o S Y → GradedOn o S p Y → Cap Y w → |F Y| ≤ b*w) :
    |F (comm (H o J g u) X)| ≤ b*(2*14*R.card*a) := by
  rw [← terms o l.sym g u,comm_sum,map_sum]
  have ha := hc.1
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ x, b*(2*(if Disjoint R (ends x) then 0 else load J x)*a) := by
      refine sum_le_sum fun x _ => ?_
      split
      · rename_i hd
        rw [hx.vanish (term_inside l.inj _ _ _ _) hd,map_zero,abs_zero]
        simp
      rename_i hd
      exact hf _ _ _ (LocalCost.joined hd) ((term_confined _ _ _ _ x).bracket hx)
        (hp.comm (term_inside l.inj _ _ _ x))
        ((term_cap l.inj l.diag l.g0 l.u0 l.small x).commutator hc)
    _ ≤ _ := by
      rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum,mul_assoc 2 (14:ℝ)]
      gcongr
      exact Hot.load_step J l.sym l.row R

end Hot

end Kondo
