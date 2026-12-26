module

public import Kondo.OneProbe
public import Kondo.Existence

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace FilterSpin

open MeasureTheory

variable {V : Type} [Fintype V] {I : Type} [Fintype I]
  {A B X Y : Op V} {ω : Op V →ₗ[ℝ] ℝ} {a : Config V → ℝ}
  {q : Config V → ℝ → ℝ} {c d r s t T : ℝ}

def Expected (f : ℝ → ℝ) (x : ℝ) := Integrable f ∧ (∫ t, f t) = x

variable {f g : ℝ → ℝ}

theorem Expected.add (h : Expected f r) (j : Expected g s) :
    Expected (fun t => f t + g t) (r+s) :=
  ⟨h.1.add j.1,by rw [integral_add h.1 j.1,h.2,j.2]⟩

theorem Expected.sub (h : Expected f r) (j : Expected g s) :
    Expected (fun t => f t - g t) (r-s) :=
  ⟨h.1.sub j.1,by rw [integral_sub h.1 j.1,h.2,j.2]⟩

theorem Expected.mul (h : Expected f r) (s : ℝ) :
    Expected (fun t => f t * s) (r*s) :=
  ⟨h.1.mul_const s,by rw [integral_mul_const,h.2]⟩

theorem Expected.le (h : Expected f r) (j : Expected g s) (he : ∀ t, f t ≤ g t) :
    r ≤ s := by
  rw [← h.2,← j.2]
  exact integral_mono h.1 j.1 he

theorem Expected.sum {F : I → ℝ → ℝ} {b : I → ℝ} (h : ∀ i, Expected (F i) (b i)) :
    Expected (fun t => ∑ i, F i t) (∑ i, b i) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact sum_congr rfl fun i _ => (h i).2

theorem Expected.matrix {P : ℝ → Op V} (h : ∀ i j, Expected (fun t => P t i j) (A i j))
    (ω : Op V →ₗ[ℝ] ℝ) : Expected (fun t => ω (P t)) (ω A) := by
  rw [← density_coords ω]
  exact Expected.sum (fun i => Expected.sum (fun j => (h i j).mul (coords ω i j)))

end FilterSpin

end Kondo
