module

public import Kondo.TrailFlow
public import Kondo.TrailSeam
public import Kondo.EdgeGround
public import Kondo.TrailLog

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

open Polymer
variable {f k : V → ℝ}

def press (o : V → ℕ) (J : V → V → ℝ) (g u a : ℝ) (f : V → ℝ) :=
  Real.log (peak (slabStep o (H o J g u) a f))

theorem press_le (m : Mild o J g u a) (hf : faint f) {b : ℝ}
    (h : Below (slabStep o (H o J g u) a f) (Real.exp b • 1)) :
    press o J g u a f ≤ b := by
  rw [press,Real.log_le_iff_le_exp (peak_pos (slab_positive m hf))]
  exact peak_le (transfer_symm _ _ _ _) h

theorem press_bound (m : Mild o J g u a) (hf : faint f) :
    Below (slabStep o (H o J g u) a f) (Real.exp (press o J g u a f) • 1) :=
  order_trans _ (slab_positive m hf)

theorem press_static (m : Mild o J g u a) (hf : faint f)
    {ω : Op V →ₗ[ℝ] ℝ} (hω : State ω) :
    ω (plane (H o J g u) o a f) ≤ 16 * (∑ i, (f i)^2) + press o J g u a f + a * ω (H o J g u) :=
  static m hf (press_bound m hf) hω

theorem press_seam (m : Mild o J g u a) (m' : Mild o K g u a)
    (hf : faint f) (hk : faint k) (B : Finset V)
    (hb : ∀ i ∉ B, ∀ j ∉ B, J i j = K i j) (he : ∀ i ∉ B, f i = k i) :
    press o J g u a f ≤ B.card + press o K g u a k :=
  press_le m hf (shift_below (H_trans _ _ _ _ m.sym) o B (seam_center m m' hf hk B hb he)
    (heat_cost m m' B hb) (press_bound m' hk))

omit [Fintype V] in
theorem faint_zero : faint (0 : V → ℝ) := fun i => by norm_num

theorem press_zero (m : Mild o J g u a) :
    press o J g u a 0 = -a * minEnergy (H o J g u) := by
  apply le_antisymm
  · apply press_le m faint_zero
    apply below_of_states
    intro ω hω
    have he := slab_ground o (H_trans o J g u m.sym) m.pos 0 (d := 0)
      (fun _ _ => by simp) hω
    simp only [map_smul,smul_eq_mul,hω.1,mul_one]
    simpa [neg_mul] using (le_abs_self _).trans he
  obtain ⟨ω,hω,he⟩ := minEnergy_exists (H o J g u)
  have hl := press_static m faint_zero hω
  simp only [plane,Pi.zero_apply,zero_smul,sum_const_zero,map_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add] at hl
  rw [he]
  linarith

end Growth

end Kondo
