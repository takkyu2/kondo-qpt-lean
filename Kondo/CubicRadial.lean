module

public import Kondo.CubicQpos
public import Kondo.CubeShell

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cubic

open DOS Real
open scoped ComplexConjugate

variable {m n N : ℕ} {d s x y g T : ℝ} {K : Cube m → Cube m → ℝ}
  {w f v : Cube m → ℝ}

def radius (k : Cube m) := max (arc (k 0)) (max (arc (k 1)) (arc (k 2)))

theorem radial4 (n : ℕ) :
    radial n (fun j => 1/((j:ℝ)+1)^4) ≤ 6-6/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [radial]
  | succ n ih =>
    rw [radial_succ,Nat.cast_succ]
    apply (add_le_add_left ih _).trans
    field_simp
    nlinarith only [show 0 ≤ (n:ℝ)^3 by positivity,show 0 ≤ (n:ℝ)^2 by positivity,
      Nat.cast_nonneg (α := ℝ) n]

theorem axis_sum (m : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ k : Period m, f (arc k)) ≤ 2 * ∑ j ∈ range (4*m+6), f j := by
  simpa only [Nat.cast_one,one_mul,mul_one,mul_comm (∑ _ ∈ _, _)]
    using arcs_sum (N := 4*m+6) (by decide : 0 < 1) f hf

theorem radial_bound (m : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ k : Cube m, f (radius k)) ≤ 8*radial (4*m+6) f := by
  rw [← Equiv.sum_comp (grid m) (fun k => f (radius k))]
  have he (k : CubeFreq m) : radius (grid m k) = max (arc k.1) (max (arc k.2.1) (arc k.2.2)) := rfl
  simp only [he,CubeFreq,Fintype.sum_prod_type]
  have h1 (i j : ℕ) := axis_sum m (fun k => f (max i (max j k))) (fun _ => hf _)
  have h2 (i : ℕ) :
      (∑ j : Period m, ∑ k : Period m, f (max i (max (arc j) (arc k)))) ≤
        2 * (2 * ∑ j ∈ range (4*m+6), ∑ k ∈ range (4*m+6), f (max i (max j k))) := by
    refine (sum_le_sum fun j _ => h1 i (arc j)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (axis_sum m (fun j => ∑ k ∈ range (4*m+6), f (max i (max j k)))
        (fun _ => sum_nonneg fun _ _ => hf _)) (by norm_num)
  refine (sum_le_sum fun i _ => h2 (arc i)).trans ?_
  simp only [← Finset.mul_sum]
  have h3 := axis_sum m (fun i => ∑ j ∈ range (4*m+6), ∑ k ∈ range (4*m+6), f (max i (max j k)))
    (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _)
  unfold radial
  linarith only [h3]

end Cubic

end Kondo
