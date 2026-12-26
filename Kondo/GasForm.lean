module

public import Kondo.GasEigen
public import Kondo.GasNorm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {V : Type} [Fintype V] {M P D Y : Op V} {a b t : ℝ}

theorem min_id : 0 < minEnergy (1 : Op V) := by
  obtain ⟨ω,hω,he⟩ := minEnergy_exists (1 : Op V)
  rw [he,hω.1]
  norm_num

theorem regular_scale (hp : 0 < minEnergy P)
    (h : Relative D P b) (ha : b < a) (hb : 0 ≤ b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Regular (a • P + t • D) := by
  intro v hv
  have h0 : 0 < size (P *ᵥ v) := by
    apply size_strict
    intro he
    have hl := hp.trans_le (minEnergy_le P (expect_state hv))
    simp [expect_apply,he] at hl
  have hx := size_add ((a • P + t • D) *ᵥ v) ((-t) • (D *ᵥ v))
  have he : (a • P + t • D) *ᵥ v + (-t) • (D *ᵥ v) = a • (P *ᵥ v) := by
    rw [add_mulVec,smul_mulVec,smul_mulVec,neg_smul,add_neg_cancel_right]
  rw [he,size_scalar,size_scalar,abs_neg,abs_of_nonneg ht.1,abs_of_nonneg (hb.trans ha.le)] at hx
  have hx' := (mul_le_of_le_one_left (nonneg (D *ᵥ v)) ht.2).trans (h v)
  linarith [mul_lt_mul_of_pos_right ha h0]

theorem form_pos (hp : 0 < minEnergy P) (hP : Pᵀ = P) (hD : Dᵀ = D)
    (h : Relative D P b) (hb : 0 ≤ b)
    {ω : Op V →ₗ[ℝ] ℝ} (hω : State ω) : 0 ≤ b * ω P + ω D := by
  have hh (x : ℝ) (hx : b < x) : 0 < x * ω P + ω D := by
    let F := fun t : ℝ => x • P + t • D
    have h0 : 0 < minEnergy (F 0) := by
      obtain ⟨σ,hσ,he⟩ := minEnergy_exists (F 0)
      rw [he]
      simp only [F,zero_smul,add_zero,map_smul,smul_eq_mul]
      exact mul_pos (hb.trans_lt hx) (hp.trans_le (minEnergy_le _ hσ))
    have hl := min_path (F := F) zero_le_one (by unfold F; fun_prop) h0
      (fun _ _ => by simp [F,hP,hD]) (fun _ ht => regular_scale hp h hx hb ht)
    simpa [F] using hl.trans_le (minEnergy_le _ hω)
  have hc : Continuous (fun x => x * ω P + ω D) := by fun_prop
  exact ge_of_tendsto (hc.continuousWithinAt (x := b) (s := Set.Ioi b))
    (eventually_mem_nhdsWithin.mono fun x hx => (hh x hx).le)

end Polymer

end Kondo
