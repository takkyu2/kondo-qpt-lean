module

public import Kondo.RevEdge
public import Kondo.RevDiag

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

theorem honey_kernel (L : ℕ) (d : ℝ) (hd : 0 < d) (ht : d ≤ 1/80000000)
    (hv : 1000000 ≤ ((L:ℝ)+3)*d) (x : Honey L) :
    let K := freeK (honeyJ L) d
    let A := kernelNorm (honeyJ L) d x
    0.22384 ≤ A ∧ A ≤ 0.2243 ∧ 0.0901 ≤ K x x ∧ K x x ≤ 0.09106 ∧
    0.13278 ≤ A-K x x ∧ A-K x x ≤ 0.1342 ∧
    ∀ j : Fin 3, 0.01949 ≤ K (honeyStep x j) x ∧ K (honeyStep x j) x ≤ 0.01959 := by
  have hl : (10000000:ℝ) ≤ (L:ℝ)+3 := by
    nlinarith only [hv,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (L:ℝ)+3)]
  have h : Reverse.Size L d := ⟨hd,ht,by exact_mod_cast hl,hv⟩
  obtain ⟨h1,h2⟩ := h.norm x
  have h3 := h.diag_low x
  have h4 := h.diag_high x
  exact ⟨h1,h2,h3,h4,by linarith only [h1,h4],by linarith only [h2,h3],
    fun j => ⟨h.edge_low x j,h.edge_high x j⟩⟩

end Kondo
