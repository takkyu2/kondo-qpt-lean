module

public import Kondo.RepSlope
public import Kondo.RepCurve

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

open Kondo.Path Thermo

theorem Region.difference (h : Region J g u ℓ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (ht : 0 < T) (htg : T ≤ g/40) (hr : ∀ i, incidence R η i ≤ 100) :
    let K := freeK J (g/20)
    |free (curve o J K R η g u g) T - free (curve o J K R η g u 0) T| ≤
      12/10^18*(Fintype.card V:ℝ)*g^2 := by
  obtain ⟨U,e,hE⟩ := modes_exist J hj
  let c := 3*((Fintype.card V:ℝ)*(4/10^18*g))
  refine le_trans (Interpolate.vary (P := fun s => s*c) h.pos ht (continuous_id.mul continuous_const)
    (curve_trans hj o (freeK J (g/20)) R η g u) ?_) (by dsimp [c]; ring_nf; exact le_rfl)
  intro s hs
  refine ⟨c,by simpa using (hasDerivAt_id' s).mul_const c,?_⟩
  let K := freeK J (g/20)
  change |gibbs (curve o J K R η g u s) T false (total V exchange) -
    2*s*gibbs (curve o J K R η g u s) T false (rkky K η)| ≤ _
  rw [curve_eq]
  exact h.slope hE ho hj hp hs ht htg (Interpolate.auxiliary h.toWeakBox o hj hp hs hr)

end Rep

end Kondo
