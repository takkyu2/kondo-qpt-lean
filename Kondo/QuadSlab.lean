module

public import Kondo.QuadDress
public import Kondo.GramFinal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

def curvature (o : V → ℕ) (A : Op V) (a : ℝ) (f : V → ℝ) :=
  quadraticGram (-A) (leg o) (ordering (Label V)) (a/2) (strengths ((a^2)⁻¹ • f))

theorem first_gram (o : V → ℕ) (hA : Aᵀ = A) (ha : 0 < a) (f : V → ℝ) :
    linearGram (-A) (leg o) (ordering (Label V)) (a/2) (strengths ((a^2)⁻¹ • f)) =
      plane A o a f := by
  have he : plane A o a ((a^2)⁻¹ • f) = (a^2)⁻¹ • plane A o a f := by
    simp only [plane,Finset.smul_sum,Pi.smul_apply,smul_eq_mul,mul_smul]
  rw [center_linear o hA,he,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]

theorem plane_symm (o : V → ℕ) (hA : Aᵀ = A) (ha : 0 < a) (f : V → ℝ) :
    (plane A o a f)ᵀ = plane A o a f := by
  rw [← first_gram o hA ha]
  simp only [linearGram,transpose_sum,transpose_smul,oneGram,transpose_mul,transpose_transpose]

theorem slab_quad (o : V → ℕ) (hA : Aᵀ = A) (ha : 0 < a) (f : V → ℝ) :
    Quad (fun s : ℝ => slabCenter o A a (s • f)) 1 (plane A o a f) (curvature o A a f) := by
  have hs (s : ℝ) : strengths ((a^2)⁻¹ • s • f) = s • strengths ((a^2)⁻¹ • f) := by
    ext j
    simp only [strengths,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [slabCenter,hs,curvature]
  rw [← first_gram o hA ha]
  exact center_quad _ _ _ _ _

theorem slab_defect (o : V → ℕ) (J : V → V → ℝ) (g u a : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0)
    (hu : 0 ≤ u) (hg : 0 ≤ g) (hb : 3*g/4+u/2 ≤ 1)
    (hw : ∀ i j, J i j ≠ 0 → 1 ≤ |J i j|) (hz : ∀ i, ∑ j, |J i j| ≤ 6)
    (ha : 0 < a) (hl : a ≤ 1/512) (f : V → ℝ) :
    let A := H o J g u
    Cap (curvature o A a f - (1/2:ℝ) • (plane A o a f)^2) (4 * ∑ i, (f i)^2) := by
  have hh := sum_defect o J g u a ho hj hd hu hg hb hw hz ha hl f
  dsimp only at hh
  rw [first_gram o (H_trans o J g u hj) ha] at hh
  exact hh

end Pulse

end Kondo
