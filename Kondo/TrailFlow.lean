module

public import Kondo.TrailEdge
public import Kondo.TrailDrift
public import Kondo.TrailPeak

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

theorem heat_cost (m : Mild o J g u a) (m' : Mild o K g u a) (B : Finset V)
    (hb : ∀ i ∉ B, ∀ j ∉ B, J i j = K i j) :
    Cap (slabHeat (H o K g u) (-(a/2)) * slabHeat (H o J g u) (a/2))
      (Real.exp ((1/4) * B.card)) := by
  refine (heat_flow _ _ (half_pos m.pos).le (fun s hs => delta_motion m' J hs)).mono
    (Real.exp_le_exp.mpr ?_)
  have hv := variation_le m' m B (fun i hi j hj => (hb i hi j hj).symm)
  have hz := mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 8))
    (div_le_div_of_nonneg_right m.small (by norm_num : (0:ℝ) ≤ 2)) (half_pos m.pos).le
    (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) B.card]

theorem shift_below {A C : Op V} (hA : Aᵀ = A) (o : V → ℕ) {f k : V → ℝ}
    {b : ℝ} (B : Finset V)
    (h : Below (slabCenter o A a f)
      (Real.exp (6/25 * B.card) • slabCenter o C a k))
    (he : Cap (slabHeat C (-(a/2)) * slabHeat A (a/2)) (Real.exp ((1/4) * B.card)))
    (hc : Below (slabStep o C a k) (Real.exp b • 1)) :
    Below (slabStep o A a f) (Real.exp (B.card + b) • 1) := by
  let D := slabHeat A (a/2)
  let E := slabHeat C (-(a/2))
  have hg := h.congr D
  have hx : Dᵀ * slabCenter o A a f * D = slabStep o A a f := by
    rw [show Dᵀ = D from slabHeat_t hA _]
    exact (slab_undress o hA _ _).symm
  have hy : Dᵀ * slabCenter o C a k * D = (E*D)ᵀ * slabStep o C a k * (E*D) := by
    rw [slab_center,transpose_mul]
    simp only [E,mul_assoc]
  rw [hx,mul_smul_comm,smul_mul_assoc,hy] at hg
  refine hg.trans (((cap_sandwich _ _ he hc).scale (Real.exp_pos _).le).trans ?_)
  rw [smul_smul,sq (Real.exp _),← Real.exp_add,← Real.exp_add,← Real.exp_add]
  apply Below.price (Below.nonneg min_id)
  rw [Real.exp_le_exp]
  linarith [Nat.cast_nonneg (α := ℝ) B.card]

end Growth

end Kondo
