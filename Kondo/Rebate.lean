module

public import Kondo.Repair

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Mirror

variable {V : Type} [Fintype V] {J K L : V → V → ℝ} {s d t : ℝ}
  {η f : V → ℝ} {A B : Matrix V V ℂ}

def bulkRate (d : ℝ) := 3 + 1/d + 8/d^4
def rimRate (d t : ℝ) := 1/(t*d^3) + 4/(3*t^5*d^6)

theorem repair_cost {x n b : ℝ} (hd : 0 < d) (ht : 0 < t)
    (hx : t*x ≤ 3*t*b + 12*replacement n b d t) :
    t * (n/d) + t⁻¹ * (x / (3*d^3)) + t*(3*n) ≤
      t*bulkRate d*n + rimRate d t*b := by
  calc
    _ = t * (n/d) + (t*x)/(3*t^2*d^3) + t*(3*n) := by field_simp
    _ ≤ t * (n/d) + (3*t*b + 12*replacement n b d t)/(3*t^2*d^3) + t*(3*n) := by
      gcongr
    _ = _ := by
      unfold replacement bulkRate rimRate
      field_simp
      ring

theorem Repairs.boundary {b : ℝ} (h : Repairs J η b) (hd : 0 < d) (ht : 0 < t)
    (f : V → ℝ) :
    minEnergy (rkky (freeK J d) η) - value J η d f ≤
      t*bulkRate d*Fintype.card V + rimRate d t*b := by
  obtain ⟨p,hv,hx⟩ := h.smooth hd ht f
  have he := gradient_value h.symm hd h.color p ht
  exact le_trans (by linarith only [he,hv]) (repair_cost hd ht hx)

theorem Repairs.subextensive {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (J : V → V → ℝ) (η : V → ℝ)
      (b : ℝ), Repairs J η b → C*b ≤ (Fintype.card V : ℝ) →
      ∀ f, minEnergy (rkky (freeK J d) η) - ε * Fintype.card V ≤ value J η d f := by
  have hc : 0 < bulkRate d := by unfold bulkRate; positivity
  let u := ε / (2*bulkRate d)
  have hu : 0 < u := by unfold u; positivity
  have hr : 0 < rimRate d u := by unfold rimRate; positivity
  refine ⟨2*rimRate d u/ε,by positivity,?_⟩
  intro V _ J η b h hb f
  rw [div_mul_eq_mul_div,div_le_iff₀ hε] at hb
  have he : u * bulkRate d = ε/2 := by unfold u; field_simp
  have h1 := h.boundary hd hu f
  rw [he] at h1
  linarith

end Mirror

end Kondo
