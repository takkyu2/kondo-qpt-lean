module

public import Kondo.ProbeLocal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Probe

open Kondo.Flow Polymer

variable {V I : Type} [Fintype V] {A B C D S X P H' : Op V}
  {a b t d k q : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

open Growth
variable {o : V → ℕ} {J : V → V → ℝ} {η f : V → ℝ} {i j : V}
  {g u δ : ℝ} {n m : ℕ} {R U : Finset V}

theorem cap_leg (p : Mild o J g u a) : LocalCost o (H o J g u) 8 :=
  Slab.bare p.inj p.sym p.diag (by norm_num : (0:ℝ) ≤ 3) p.row p.g0 p.u0
    (show 2*3+(3*g/4+u/2) ≤ 8 by linarith [p.onsite])

theorem coeff_cap (p : Mild o J g u a) (i : V) (n : ℕ) :
    Cap (a^n • Slab.term (H o J g u) o i n) ((1/2:ℝ)^n) := by
  refine (Slab.cap_scaled (cap_leg p) p.inj p.pos.le i n).mono ?_
  exact pow_le_pow_left₀ (by have := p.pos; positivity) (by linarith [p.small]) _

theorem trunc_cap (p : Mild o J g u a) (i : V) (n : ℕ) :
    Cap (trunc (H o J g u) o a n i) 2 := by
  refine (Cap.sum (range n) fun k _ => coeff_cap p i k).mono ?_
  have he := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  exact (he.summable.sum_le_tsum (range n) (fun j _ => by positivity)).trans_eq
    (he.tsum_eq.trans (by norm_num))

theorem tail_cap (p : Mild o J g u a) (i : V) (n : ℕ) :
    Cap (trunc (H o J g u) o a n i - Slab.slab (H o J g u) o a i) (2*(1/2:ℝ)^n) := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u p.sym)
  have hu : a*8 < 1 := by linarith [p.small]
  have he := (hasSum_nat_add_iff' n).mpr (Slab.inserted (cap_leg p) p.inj p.pos.le hu i)
  rw [Slab.slab_eq L (cap_leg p) p.inj p.pos.le hu]
  have hh : HasSum (fun j : ℕ => (1/2:ℝ)^(j+n)) (2*(1/2:ℝ)^n) := by
    simp only [pow_add]
    have hr := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    norm_num at hr
    exact hr.mul_right _
  have hc := (Cap.series (fun j => coeff_cap p i (j+n)) he hh).scale (-1)
  simpa [trunc] using hc

end Probe

end Kondo
