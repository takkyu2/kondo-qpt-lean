module

public import Kondo.GasLog
public import Kondo.QuadDress

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {V : Type} [Fintype V] {M P D Y : Op V} {a b t : ℝ}

open Pulse

theorem exp_id (x : ℝ) :
    exp (x • (1 : Op V)) = Real.exp x • (1 : Op V) := by
  rw [← diagonal_one,← diagonal_smul,Matrix.exp_diagonal,← diagonal_smul]
  congr 1
  ext i
  simp only [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,mul_one,Real.exp_eq_exp_ℝ]

theorem exp_shift (M : Op V) (x : ℝ) : exp (x • (1 : Op V) + M) = Real.exp x • exp M := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left M).smul_left x),exp_id,
    smul_mul_assoc,one_mul]

theorem to_static {k : ℝ} (hM : Mᵀ = M) (hY : Yᵀ = Y)
    (h : Below (exp Y) (Real.exp k • P))
    (g : Below P (Real.exp b • exp (a • M))) :
    Below Y ((k+b) • (1 : Op V) + a • M) := by
  apply log_order hY (by simp [hM])
  rw [exp_shift,Real.exp_add,← smul_smul]
  exact h.trans (g.scale (Real.exp_pos _).le)

theorem static_slab {k : ℝ} (o : V → ℕ) (f : V → ℝ)
    (hM : Mᵀ = M) (hY : Yᵀ = Y)
    (hc : Below (exp Y) (Real.exp k • slabCenter o M a f))
    (h : Below (slabStep o M a f) (Real.exp b • 1))
    {ω : Op V →ₗ[ℝ] ℝ} (hω : State ω) : ω Y ≤ k+b + a * ω M := by
  have g : Below (slabCenter o M a f) (Real.exp b • exp (a • M)) := by
    let B := slabHeat M (-(a/2))
    have he : Bᵀ * B = exp (a • M) := by
      rw [show Bᵀ = B from slabHeat_t hM _]
      unfold B slabHeat
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,
        show - -(a/2)+ - -(a/2) = a by ring]
    have hh := h.congr B
    rw [slab_center]
    rwa [mul_smul_comm,smul_mul_assoc,mul_one,he] at hh
  have hh := (to_static hM hY hc g).states hY (by simp [hM]) hω
  simpa [hω.1] using hh

end Polymer

end Kondo
