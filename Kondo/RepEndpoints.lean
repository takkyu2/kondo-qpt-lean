module

public import Kondo.RepStep
public import Kondo.InterpBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Rep

open Kondo.Flow

open DOS Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

open Thermo Kondo.Path

theorem ends (h : Region J g u ℓ) (ho : Function.Injective o)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (ht : 0 < T) (htg : T ≤ g/40) (hr : ∀ i, incidence R η i ≤ 100) :
    let K := freeK J (g/20)
    let Z := H o J g u + g^2 • (rkky R η - rkky K η)
    |free Z T - (free (H o J 0 u) T + g^2 * free (rkky R η) (T/g^2) +
      T*Real.log (trace (1 : Op V)))| ≤
      12/10^18*(Fintype.card V:ℝ)*g^2 := by
  have hh := h.difference ho hj hp ht htg hr
  let K := freeK J (g/20)
  have he : curve o J K R η g u g = H o J g u + g^2 • (rkky R η - rkky K η) := by
    rw [curve_eq,zero_sub,neg_smul,smul_sub,sub_eq_add_neg]
  have hz : curve o J K R η g u 0 = H o J 0 u + g^2 • rkky R η := by simp [curve_eq]
  have hg := h.pos
  dsimp only at hh ⊢
  rw [he,hz,Sectors.reference ho hj hp R u T (by positivity)] at hh
  exact hh

theorem bound (h : Region J g u ℓ) (ho : Function.Injective o)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (ht : 0 < T) (htg : T ≤ g/40) (hr : ∀ i, incidence R η i ≤ 100) :
    let K := freeK J (g/20)
    let ω := gibbs (H o J g u) T false
    free (rkky R η) (T/g^2) - free (rkky K η) (T/g^2) ≤
      ω (rkky R η) - ω (rkky K η) + 24/10^18*(Fintype.card V:ℝ) := by
  let K := freeK J (g/20)
  have hk (i : V) : incidence K η i ≤ 100 := ((h.matching hj hp).1 i).trans (by norm_num)
  have h1 := ends h ho hj hp ht htg hk
  have h2 := ends h ho hj hp ht htg hr
  have ha := H_trans o J g u hj
  have hs : (H o J g u + g^2 • (rkky R η - rkky K η))ᵀ =
      H o J g u + g^2 • (rkky R η - rkky K η) := by
    rw [transpose_add,ha,transpose_smul,transpose_sub,rkky_trans,rkky_trans]
  have he := tangent ha hs ht
  rw [add_sub_cancel_left,map_smul,map_sub,smul_eq_mul] at he
  have hg := h.pos
  simp only [K,sub_self,smul_zero,add_zero] at h1
  simp only [K] at he
  dsimp only at h2 ⊢
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < g^2)).mp
  linarith only [(abs_le.mp h1).2,(abs_le.mp h2).1,he]

end Rep

end Kondo
