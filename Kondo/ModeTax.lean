module

public import Kondo.ModeOpt

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Readout

variable {V : Type} [Fintype V] {J K U : V → V → ℝ} {η f g v w e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ}

def surplus (y m r : ℝ) :=
  (max 0 (y*m-Real.sqrt (y*r)/((2:ℕ):ℝ)))^2/(((2:ℕ):ℝ)*y*m)

theorem peak {y m r : ℝ} (hy : 0 ≤ y) (hm : 0 ≤ m) :
    ∃ u : ℝ, 0 ≤ u ∧
      y*(u-u^2/2)*m-u*Real.sqrt (y*r)/2 = surplus y m r := by
  simp only [surplus,Nat.cast_ofNat]
  rcases le_total (y*m-Real.sqrt (y*r)/2) 0 with h|h
  · exact ⟨0,le_rfl,by simp [max_eq_left h]⟩
  rw [max_eq_right h]
  rcases (mul_nonneg hy hm).eq_or_lt with he|he
  · exact ⟨0,le_rfl,by simp [mul_assoc (2:ℝ) y m,← he]⟩
  refine ⟨(y*m-Real.sqrt (y*r)/2)/(y*m),div_nonneg h he.le,?_⟩
  have ha := left_ne_zero_of_mul he.ne'
  have hb := right_ne_zero_of_mul he.ne'
  field_simp
  ring

theorem Eigen.surplus (h : Eigen K U e) (hk : ∀ i j, K i j = K j i) (hn : ∀ i j, 0 ≤ K i j)
    (hw : State ω) (hs : ∀ i j, 0 ≤ K i j * (η i*η j*zz ω i j))
    {δ : ℝ} (ht : ∀ F G : V → V → ℝ,
      ω (gain K η F G) - damage F K η ω - ∑ k, fee K (G k) ≤ δ) :
    ∑ k, Readout.surplus (e k) (mass η ω (U k)) (load K η ω (U k)) ≤ δ := by
  choose u hu hv using fun k =>
    peak (r := load K η ω (U k)) (h.pos hk hn k) (mass_nn hw η (U k))
  exact le_trans (le_of_eq (sum_congr rfl fun k _ => (hv k).symm)) (h.optimize hk hn hs ht u hu)

end Readout

end Kondo
