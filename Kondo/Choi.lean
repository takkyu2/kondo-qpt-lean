module

public import Kondo.Kraus

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker

namespace Kondo

namespace Choi

variable {D I : Type} [Fintype D] [Fintype I]

variable {F : D → D → Duo I}

def matrix (F : D → D → Duo I) : Matrix (D × I × I) (D × I × I) ℝ :=
  Matrix.of fun x y => F x.1 y.1 (x.2.1,y.2.1) (x.2.2,y.2.2)

omit [Fintype D] [Fintype I] in
theorem Good.positive (h : Good F) : (matrix F).PosSemidef := by
  obtain ⟨T,t,A,hA⟩ := h
  let B : Matrix (D × I × I) T ℝ := Matrix.of fun x i => A x.1 i x.2.1 x.2.2
  have he : matrix F = B * Bᴴ := by
    ext x y
    simp only [matrix,of_apply,hA,Matrix.sum_apply,kronecker_apply,Matrix.mul_apply,
      conjTranspose_apply,star_trivial,B]
  rw [he]
  exact posSemidef_self_mul_conjTranspose _

theorem positive_good (h : (matrix F).PosSemidef) : Good F := by
  obtain ⟨R,hr,he⟩ := Mirror.sqrt_pos h
  refine ⟨D × I × I,inferInstance,fun a k => Matrix.of fun i j => R (a,i,j) k,?_⟩
  intro a b
  ext ⟨i,j⟩ ⟨l,m⟩
  change matrix F (a,i,l) (b,j,m) = _
  have hd : R * Rᵀ = matrix F := by rw [Fold.real_pos_trans hr,he]
  rw [← hd,Matrix.mul_apply]
  simp only [Matrix.sum_apply,kronecker_apply,of_apply,transpose_apply]

open scoped MatrixOrder Matrix.Norms.L2Operator

theorem good_limit {α : Type} {s : Filter α} [s.NeBot] {G : α → D → D → Duo I}
    (h : ∀ᶠ n in s, Good (G n))
    (he : ∀ a b, Tendsto (fun n => G n a b) s (𝓝 (F a b))) : Good F := by
  have hm : Tendsto (fun n => matrix (G n)) s (𝓝 (matrix F)) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_pi_nhds.mpr
    intro y
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (he x.1 y.1) (x.2.1,y.2.1)) (x.2.2,y.2.2)
  apply positive_good
  apply nonneg_iff_posSemidef.mp
  exact ge_of_tendsto hm (h.mono fun _ hn => hn.positive.nonneg)

end Choi

end Kondo
