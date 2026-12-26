module

public import Kondo.InterpStep
public import Kondo.SectorFree
public import Kondo.QComparison

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Interpolate

open Thermo Kondo.Path Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B D X Y : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

theorem ends (h : DOS.WeakBox J g ℓ) (ho : Function.Injective o)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (ht : 0 < T) (htg : T ≤ g/40) (hr : ∀ i, incidence R η i ≤ 100) :
    let K := freeK J (g/20)
    let Z := H o J g 0 + g^2 • (rkky R η - rkky K η)
    |free Z T - (free (H o J 0 0) T + g^2 * free (rkky R η) (T/g^2) +
      T*Real.log (trace (1 : Op V)))| ≤
      0.02664*(Fintype.card V:ℝ)*g^3*ℓ^2 := by
  have hh := difference h ho hj hp ht htg hr
  let K := freeK J (g/20)
  have he : curve o J K R η g g = H o J g 0 + g^2 • (rkky R η - rkky K η) := by
    rw [curve_eq,zero_sub,neg_smul,smul_sub,sub_eq_add_neg]
  have hz : curve o J K R η g 0 = H o J 0 0 + g^2 • rkky R η := by simp [curve_eq]
  have hg := h.pos
  dsimp only at hh ⊢
  rw [he,hz,Sectors.reference ho hj hp R 0 T (by positivity)] at hh
  exact hh

theorem bound (h : DOS.WeakBox J g ℓ) (ho : Function.Injective o)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (ht : 0 < T) (htg : T ≤ g/40) (hr : ∀ i, incidence R η i ≤ 100) :
    let K := freeK J (g/20)
    let ω := gibbs (H o J g 0) T false
    free (rkky R η) (T/g^2) - free (rkky K η) (T/g^2) ≤
      ω (rkky R η) - ω (rkky K η) + 0.05328*(Fintype.card V:ℝ)*exchangeErrorScale g := by
  let K := freeK J (g/20)
  have hk (i : V) : incidence K η i ≤ 100 := ((h.matching hj hp).1 i).trans (by norm_num)
  have h1 := ends h ho hj hp ht htg hk
  have h2 := ends h ho hj hp ht htg hr
  have ha := H_trans o J g 0 hj
  have hs : (H o J g 0 + g^2 • (rkky R η - rkky K η))ᵀ =
      H o J g 0 + g^2 • (rkky R η - rkky K η) := by
    rw [transpose_add,ha,transpose_smul,transpose_sub,rkky_trans,rkky_trans]
  have he := tangent ha hs ht
  rw [add_sub_cancel_left,map_smul,map_sub,smul_eq_mul] at he
  have hg := h.pos
  simp only [K,sub_self,smul_zero,add_zero] at h1
  simp only [K] at he
  dsimp only at h2 ⊢
  rw [exchangeErrorScale,Nat.cast_ofNat,← h.scale]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < g^2)).mp
  linarith only [(abs_le.mp h1).2,(abs_le.mp h2).1,he]

end Interpolate

end Kondo
