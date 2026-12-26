module

public import Kondo.GasLine
public import Kondo.GasMean
public import Kondo.GasSym

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {T : Type} [DecidableEq T] {N : T → Finset T} {w q : T → ℝ}
  {R S U : Finset T} {i : T} {b : ℝ}
variable {V : Type} [Fintype V] {X G : Finset T → Op V}

omit [DecidableEq T] in
theorem penalty_nn (d : Dilute N w q) (U : Finset T) : 0 ≤ penalty N q U :=
  sum_nonneg fun i _ => mul_nonneg (d.q0 i) (sum_nonneg fun j _ => d.q0 j)

theorem tangent_scaled (p : Pieces N w X) (d : Dilute N w q)
    (U : Finset T) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Relative (t • tangent (first X U) (line X U t) (slope X U t))
      (line X U t) (t * (2 * t * penalty N q U)) := by
  have hl := drift_left (p.scale ht.1) (d.scale ht) U
  have hr := drift_right (p.scale ht.1) (d.scale ht) U
  have eq : (∑ i ∈ U, scale X t {i}) = t • first X U := by
    simp [first,scale,Finset.smul_sum]
  have he : penalty N (t • q) U = t * (t * penalty N q U) := by
    simp [penalty,Finset.mul_sum,mul_left_comm,mul_assoc]
  rw [eq,← slope_total,he,smul_mul_assoc,← smul_sub] at hl
  rw [eq,← slope_total,he,mul_smul_comm,← smul_sub] at hr
  have hg := (hl.add hr).scale (1/2)
  rw [tangent,smul_comm,smul_add]
  rw [show |(1:ℝ)/2| * (2*(t*(t*penalty N q U)) + 2*(t*(t*penalty N q U))) =
    t * (2*t*penalty N q U) by rw [abs_of_pos (by norm_num)]; ring] at hg
  exact hg

theorem line_form (p : Pieces N w X) (d : Dilute N w q) (U : Finset T)
    (hs : ∀ s, (line X U s)ᵀ = line X U s) (hY : (first X U)ᵀ = first X U)
    (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Below 0 ((2*t*penalty N q U) • line X U t +
      tangent (first X U) (line X U t) (slope X U t)) := by
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  refine tangential (line_pos p d U hs ht') (hs _) (sym_deriv (line_deriv _ _ _) hs) hY
    (fun v => ?_) (mul_nonneg (mul_nonneg (by norm_num) ht.1.le) (penalty_nn d U))
  have h := tangent_scaled p d U t ht' v
  rw [smul_mulVec,size_scalar,abs_of_pos ht.1,mul_assoc t] at h
  exact le_of_mul_le_mul_left h ht.1

end Polymer

end Kondo
