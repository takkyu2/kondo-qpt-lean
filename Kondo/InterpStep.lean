module

public import Kondo.InterpVary
public import Kondo.InterpSlope
public import Kondo.InterpExtra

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

def curve (o : V → ℕ) (J K R : V → V → ℝ) (η : V → ℝ) (g s : ℝ) :=
  parabola (H o J 0 0 + g^2 • rkky R η) (total V exchange) (rkky K η) 0 s

theorem curve_eq (o : V → ℕ) (J K R : V → V → ℝ) (η : V → ℝ) (g s : ℝ) :
    curve o J K R η g s =
      H o J s 0 + (g^2 • rkky R η + (0-s^2) • rkky K η) := by
  rw [curve,parabola,← H_linear o J s]
  abel

theorem curve_trans (hj : ∀ i j, J i j = J j i) (o : V → ℕ)
    (K R : V → V → ℝ) (η : V → ℝ) (g s : ℝ) :
    (curve o J K R η g s)ᵀ = curve o J K R η g s := by
  rw [curve_eq,transpose_add,transpose_add,transpose_smul,transpose_smul,
    H_trans o J _ _ hj,rkky_trans,rkky_trans]

theorem difference (h : DOS.WeakBox J g ℓ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (ht : 0 < T) (htg : T ≤ g/40) (hr : ∀ i, incidence R η i ≤ 100) :
    let K := freeK J (g/20)
    |free (curve o J K R η g g) T - free (curve o J K R η g 0) T| ≤
      0.02664*(Fintype.card V:ℝ)*g^3*ℓ^2 := by
  obtain ⟨U,e,hE⟩ := modes_exist J hj
  refine le_trans (vary h.pos ht ?_ (curve_trans hj o (freeK J (g/20)) R η g) ?_)
    (DOS.integralErr_end _ (Nat.cast_nonneg _) h.toSmall)
  · exact continuous_iff_continuousAt.mpr fun _ =>
      (DOS.integralErr_deriv _ _ _ _).continuousAt
  intro s hs
  refine ⟨_,DOS.integralErr_deriv _ _ _ _,?_⟩
  let K := freeK J (g/20)
  change |gibbs (curve o J K R η g s) T false (total V exchange) -
    2*s*gibbs (curve o J K R η g s) T false (rkky K η)| ≤ _
  rw [curve_eq]
  exact slope h hE ho hj hp hs ht htg (auxiliary h o hj hp hs hr)

end Interpolate

end Kondo
