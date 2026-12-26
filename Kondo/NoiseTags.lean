module

public import Kondo.NoisePath
public import Kondo.NoiseRate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick

variable {I J D V : Type} {C : I → I → ℝ} {G H : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r s b m t : ℝ}

def Realized (C : I → I → ℝ) (p : J → I) (a : J → ℝ) (K : J → J → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∃ (V : Type) (_ : Fintype V) (u : J → V → ℝ),
    (∀ i, a i^2 + u i ⬝ᵥ u i ≤ 1) ∧
    ∀ i j, K i j = (u i ⬝ᵥ u j) * C (p i) (p j)

/-- Uniform bound on all Gaussian moments after tensoring the fields with
unit-ball vectors, including different vectors at repeated space-time labels. -/
def Gaussian (C : I → I → ℝ) (b : ℝ) : Prop :=
  ∀ ⦃J : Type⦄ ⦃p : J → I⦄ ⦃K : J → J → ℝ⦄, Realized C p (fun _ => 0) K →
    ∀ W : List J, |pf K W| ≤ b^W.length

theorem Realized.drop (h : Realized C p a K) : Realized C p (fun _ => 0) K := by
  obtain ⟨_,V,hV,u,hu,hk⟩ := h
  exact ⟨fun _ => le_rfl,V,hV,u,fun i => by linarith only [hu i,sq_nonneg (a i)],hk⟩

theorem Realized.shrink (h : Realized C p a K) (ht : t ∈ Set.Icc 0 1) :
    Realized C p (fun i => t*a i) K := by
  obtain ⟨ha,V,hV,u,hu,hk⟩ := h
  refine ⟨fun i => mul_nonneg ht.1 (ha i),V,hV,u,fun i => ?_,hk⟩
  exact le_trans (add_le_add_left (pow_le_pow_left₀ (mul_nonneg ht.1 (ha i))
    (mul_le_of_le_one_left (ha i) ht.2) 2) _) (hu i)

theorem Realized.flow (h : Realized C p a K) (ht : t ∈ Set.Icc 0 1) :
    Realized C p (fun i => t*a i) (path p a K C t) := by
  obtain ⟨ha,V,hV,u,hu,hk⟩ := h
  let v (i : J) : Option V → ℝ := fun k => k.elim (Real.sqrt (1-t^2) * a i) (u i)
  have hn : 0 ≤ 1-t^2 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ ht.1 ht.2 2)
  have hv (i j : J) : v i ⬝ᵥ v j = (1-t^2)*(a i*a j)+u i ⬝ᵥ u j := by
    rw [dotProduct,Fintype.sum_option]
    simp only [v,Option.elim_none,Option.elim_some,dotProduct]
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt hn]
  refine ⟨fun i => mul_nonneg ht.1 (ha i),Option V,inferInstance,v,fun i => ?_,fun i j => ?_⟩
  · rw [hv]
    linarith only [hu i]
  rw [path,hv,hk]
  ring

end Noise

end Kondo
