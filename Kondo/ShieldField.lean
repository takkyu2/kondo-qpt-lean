module

public import Kondo.TrailDilute
public import Kondo.EdgeMax

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

open Mirror
variable {η f b c : V → ℝ} {t ε : ℝ}

def calm (f : V → ℝ) : Prop := ∀ i, |f i| ≤ 1/600

omit [Fintype V] in
theorem calm.small (hf : calm f) : smallField f := fun i => (hf i).trans (by norm_num)

theorem calm.inherit (hf : calm f) (hb : b ∈ options f) : calm b := by
  intro i
  obtain ⟨k,_,hk⟩ := mem_image.mp (available.mp hb i)
  rw [← hk]
  exact hf k

def sparse (J : V → V → ℝ) : Prop := ∀ i, ∑ j, J i j ^ 2 ≤ 3

theorem calm.twisted (hf : calm f) (hp : bipartite J η) (hs : sparse J) :
    faint (twist J η f) := by
  intro i
  rw [twist,abs_mul,abs_sign hp.1,one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ ((mul_le_mul_of_nonneg_right (hs i) (by norm_num : (0:ℝ) ≤ 1/300)).trans
    (by norm_num : (3:ℝ)*(1/300) ≤ 1/100))
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hf i,hf j])) (sq_nonneg _)

theorem twist_sq (hp : bipartite J η) (hs : sparse J) (f : V → ℝ) :
    ∑ i, (twist J η f i)^2 ≤ 3 * edges J f := by
  rw [edges,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [twist,mul_pow,pow_two (η i),hp.1,one_mul]
  have he := sum_mul_sq_le_sq_mul_sq univ (J i) (fun j => J i j * (f i - f j))
  simp only [← mul_assoc,← sq] at he
  exact he.trans (mul_le_mul_of_nonneg_right (hs i) (sum_nonneg fun _ _ => sq_nonneg _))

end Growth

end Kondo
