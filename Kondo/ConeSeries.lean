module

public import Kondo.BitNorm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

def ray (A C : Op V) (t : ℝ) (n : ℕ) :=
  (t^n / (n.factorial : ℝ)) • Slab.nest A n C

theorem ray_chart (L : Levels A) (C : Op V) (t : ℝ) (i j : Config V) :
    HasSum (fun n : ℕ => Slab.coeff L i j (ray A C t n))
      (Slab.coeff L i j (Slab.motion A C t)) := by
  have he (x : ℝ) : HasSum (fun n : ℕ => x^n / n.factorial) (Real.exp x) := by
    simpa only [NormedSpace.expSeries_apply_eq',smul_eq_mul,← Real.exp_eq_exp_ℝ,
      div_eq_inv_mul] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) x
  have h : Slab.coeff L i j (Slab.motion A C t) =
      Real.exp (t*(L.e i - L.e j)) * L.rep C i j := by
    change L.rep _ i j = _
    rw [Slab.motion,L.rep_mul,L.rep_mul,Slab.exp_chart,Slab.exp_chart,
      Matrix.mul_diagonal,Matrix.diagonal_mul,mul_right_comm,← Real.exp_add]
    congr 2
    ring
  rw [h]
  refine ((he _).mul_right _).congr_fun ?_
  intro n
  change L.rep _ i j = _
  rw [ray,map_smul,Matrix.smul_apply,smul_eq_mul,Slab.nest_chart,mul_pow]
  ring

theorem leg_cap (ho : Function.Injective o) (j : Label V) :
    Confined o {j.1} (leg o j) ∧ Cap (leg o j) 1 := by
  unfold leg
  split
  · refine ⟨?_,(cap_electron ho _ _).tr⟩
    change Confined _ _ (place o j.1 true (Kondo.lower j.2.1))ᵀ
    rw [place_trans]
    exact Confined.put (lower_odd _).transpose (mem_singleton_self _)
  exact ⟨Confined.field _ _ _,cap_electron ho _ _⟩

theorem ray_cap (ha : LocalCost o A r) (ho : Function.Injective o)
    (j : Label V) (n : ℕ) {w : ℝ} (ht : |t| * (2*r) ≤ w) :
    Cap (ray A (leg o j) t n) (w^n) := by
  obtain ⟨hc,hb⟩ := leg_cap ho j
  have hh := Slab.nested ha hc hb (s := 1) (by simp) n
  have h0 := ha.1
  refine (hh.scale _).mono (le_trans ?_ (pow_le_pow_left₀ (by positivity) ht n))
  rw [abs_div,abs_pow,abs_of_nonneg (by positivity : (0:ℝ) ≤ n.factorial),
    Slab.rise,Nat.one_ascFactorial,mul_pow]
  have : 0 < (n.factorial : ℝ) := by positivity
  rw [mul_pow]
  exact le_of_eq (by field_simp;ring)

theorem ray_sum (L : Levels A) (ha : LocalCost o A r) (ho : Function.Injective o)
    (j : Label V) {w : ℝ} (ht : |t| * (2*r) ≤ w) (hw : w < 1) :
    HasSum (ray A (leg o j) t) (Slab.motion A (leg o j) t) := by
  have h0 : 0 ≤ w := (mul_nonneg (abs_nonneg _) (by have := ha.1; positivity)).trans ht
  have hm := Cap.summable (fun n => ray_cap ha ho j n ht) (summable_geometric_of_lt_one h0 hw)
  convert hm.hasSum using 1
  apply Slab.rep_inj L
  ext i k
  exact (ray_chart L _ _ i k).unique (hm.hasSum.map (Slab.coeff L i k) (Slab.coeff L i k).continuous)

end Pulse

end Kondo
