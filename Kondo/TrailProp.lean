module

public import Kondo.TrailData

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

theorem gram_flow {B : ℝ → Op V} {Q : ℝ → Op V} {t k : ℝ}
    (ht : 0 ≤ t) (hB : B 0 = 1) (hd : ∀ s, HasDerivAt B (Q s * B s) s)
    (hc : ∀ s ∈ Set.Icc (0:ℝ) t, Cap (Q s) k) :
    Cap (B t) (Real.exp (k*t)) := by
  refine ⟨(Real.exp_pos _).le,fun v => ?_⟩
  let F := fun s => Real.exp (-2*k*s) * pairing v v ((B s)ᵀ * B s)
  have he (s : ℝ) : F s = Real.exp (-2*k*s) * size (B s *ᵥ v)^2 := by
    rw [Cap.gram]; rfl
  have hh (s : ℝ) := ((hasDerivAt_id' s).const_mul (-2*k)).exp.mul
    ((pairing v v).hasFDerivAt.comp_hasDerivAt s
      (((dag V).hasFDerivAt.comp_hasDerivAt s (hd s)).mul (hd s)))
  have hm : AntitoneOn F (Set.Icc (0:ℝ) t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s _ => (hh s).continuousAt.continuousWithinAt)
      (fun s _ => (hh s).hasDerivWithinAt)
    intro s hs
    let x := B s *ᵥ v
    have hb := (le_abs_self _).trans ((dot_le x (Q s *ᵥ x)).trans
      (mul_le_mul_of_nonneg_left ((hc s (interior_subset hs)).2 x) (nonneg x)))
    have ht' (A D : Op V) : pairing v v (Aᵀ * D) = (A *ᵥ v) ⬝ᵥ (D *ᵥ v) := by
      change v ⬝ᵥ (Aᵀ * D) *ᵥ v = _
      rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
    change (Real.exp (-2*k*s) * (-2*k*1)) * pairing v v ((B s)ᵀ * B s) +
      Real.exp (-2*k*s) * pairing v v ((Q s * B s)ᵀ * B s + (B s)ᵀ * (Q s * B s)) ≤ 0
    rw [map_add,ht',ht',ht',← mulVec_mulVec,dotProduct_comm (Q s *ᵥ _),dot_sq]
    unfold x at hb
    linarith only [mul_le_mul_of_nonneg_left hb (Real.exp_pos (-2*k*s)).le]
  have hg := hm (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  rw [he,he,hB,one_mulVec,mul_zero,Real.exp_zero,one_mul,neg_mul,neg_mul,
    Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hg
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le (nonneg _))
  rwa [mul_pow,← Real.exp_nat_mul,Nat.cast_ofNat,← mul_assoc]

end Growth

end Kondo
