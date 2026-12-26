module

public import Kondo.MeshEnergy
public import Kondo.MeshMass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {I : Type} [Fintype I] [DecidableEq I] {Ω D A B : Matrix I I ℝ}
  {f u v : I → ℝ} {s t r : ℝ}

theorem Peak.cross_scale (p : Peak Ω D) (hs : 0 < s) (hd : D * Ω = Ω * D) :
    ‖D * green Ω s * green Ω (2*s)‖ ≤ 2/s^3 := by
  have he := p.step hs (show 0 < 2*s by positivity)
  rw [show (2*s)^2-s^2 = 3*s^2 by ring] at he
  have hc : D * green Ω s * green Ω (2*s) =
      D * green Ω s * green Ω s -
        (3*s^2) • (D * green Ω s * green Ω s * green Ω (2*s)) := by
    rw [mul_assoc (D * green Ω s),← mul_smul_comm,← mul_sub,← eq_sub_iff_add_eq.mpr he.symm]
  have hh : ‖D * green Ω s * green Ω s‖ ≤ 1/s^3 := by
    rw [p.comm hs hd]
    exact p.double hs
  rw [hc]
  apply le_trans (norm_sub_le _ _)
  rw [scale_norm,abs_of_pos (by positivity : 0 < 3*s^2)]
  refine (add_le_add hh (mul_le_mul_of_nonneg_left
    (product_norm hh (p.norm (by positivity : 0 < 2*s))) (by positivity))).trans ?_
  field_simp
  norm_num

theorem Peak.reduce (p : Peak Ω D) (hs : 0 < s) (hd : D * Ω = Ω * D)
    (h : ‖D * green Ω (2*s)‖ ≤ 12/(2*s)) : ‖D * green Ω s‖ ≤ 12/s := by
  have he := p.step hs (show 0 < 2*s by positivity)
  rw [show (2*s)^2-s^2 = 3*s^2 by ring] at he
  rw [he,mul_add,mul_smul_comm,← mul_assoc]
  apply le_trans (norm_add_le _ _)
  rw [scale_norm,abs_of_pos (by positivity : 0 < 3*s^2)]
  refine (add_le_add h (mul_le_mul_of_nonneg_left (p.cross_scale hs hd)
    (by positivity))).trans_eq ?_
  field_simp
  ring

theorem Peak.gradient (p : Peak Ω D) (hs : 0 < s) (hd : D * Ω = Ω * D) :
    ‖D * green Ω s‖ ≤ 12/s := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (‖D‖/s) (by norm_num : (1:ℝ)<2)
  rw [div_lt_iff₀ hs] at hn
  induction n generalizing s with
  | zero =>
    rw [pow_zero,one_mul] at hn
    refine (product_norm hn.le (p.norm hs)).trans ?_
    field_simp
    norm_num
  | succ n ih =>
    rw [pow_succ,mul_assoc] at hn
    exact p.reduce hs hd (ih (by positivity) hn)

end Mesh

end Kondo
