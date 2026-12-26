module

public import Kondo.ProbeBatch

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

variable {F : V × V → ℝ}

theorem Sample.edge_cost (h : Sample J η k U F f) (hs : sparse J) :
    Arrows.cost J F ≤ 3*k^3 := by
  have hi (i : V) : Arrows.row J F i ≤ 3*k^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs i) (sq_nonneg k))
    rw [Finset.sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [mul_pow,← sq_abs (F (i,j))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (h.bound _) _) (sq_nonneg _)
  have he : (∑ i ∈ U, Arrows.row J F i) = Arrows.cost J F := by
    refine sum_subset (subset_univ _) fun i _ hi' => ?_
    have hx (j : V) : F (i,j) = 0 := by by_contra hn; exact hi' (h.start _ hn)
    simp [Arrows.row,hx]
  rw [← he]
  refine (sum_le_sum fun i _ => hi i).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h.width (by positivity : 0 ≤ 3*k^2)).trans_eq (by ring)

theorem Sample.couple (h : Sample J η k U F f) (p : Mild o J g u a) (hω : State ω) :
    |ω (Pulse.plane (H o J g u) o a (Arrows.source J η F) * M f)| ≤ 2*k^2 := by
  have hx := (approx_tail p h.mass 0).scale (-1)
  simp only [approx,trunc,range_zero,sum_empty,smul_zero,sum_const_zero,zero_sub,
    neg_one_smul,neg_neg,abs_neg,abs_one,one_mul,pow_zero,mul_one] at hx
  exact ((hx.mul (cap_M h.size)).mean hω).trans_eq (by ring)

theorem squares (h : ∑ i, |f i| ≤ k) : ∑ i, (f i)^2 ≤ k^2 := by
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) h 2)
  rw [pow_two,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← sq_abs,pow_two]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) (mem_univ i))
    (abs_nonneg _)

theorem Sample.spin_cost (h : Sample J η k U F f) (p : Mild o J g u a) (hω : State ω) :
    a * dirichlet (H o J g u) ω (M f) ≤ k^2 := by
  have hh := f_sum_bound o J g u f p.g0 hω
  have hg : g/2 ≤ 1 := by linarith [p.onsite,p.u0]
  have hl := hh.trans ((mul_le_of_le_one_left
    (sum_nonneg fun i _ => sq_nonneg (f i)) hg).trans (squares h.size))
  have he : dirichlet (H o J g u) ω (M f) ≤ k^2 := by
    rw [dirichlet,Nat.cast_ofNat]
    linarith [sq_nonneg k]
  exact (mul_le_mul_of_nonneg_left he p.pos.le).trans
    (mul_le_of_le_one_left (sq_nonneg _) (by linarith [p.small]))

end Probe

end Kondo
