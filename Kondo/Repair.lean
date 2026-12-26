module

public import Kondo.Tracks

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Mirror

variable {V : Type} [Fintype V] {J K L : V → V → ℝ} {s d t : ℝ}
  {η f : V → ℝ} {A B : Matrix V V ℂ}

/-- B is the cost of replacing a torus by a rectangle in each direction.
The matrix K includes the seam, L keeps just the two slanted directions. -/
structure Repairs (J : V → V → ℝ) (η : V → ℝ) (B : ℝ) : Prop where
  symm : ∀ i j, J i j = J j i
  color : ∀ i, η i * η i = 1
  bound : ∀ p, smallField p → edges J p ≤ 3*Fintype.card V
  strip : ∀ p, ∃ K L : V → V → ℝ, (∀ i j, K i j = K j i) ∧ bipartite K η ∧
    (∀ i j, L i j = L j i) ∧ diffSq J K ≤ B ∧ 3*edges L p ≤ 2*edges J p ∧
    ∀ z, smallField z → (∀ i j, Tracks K L η i j → z i = z j) → edges J z ≤ edges L z + B

theorem distK_symm (J K : V → V → ℝ) : distK J K = distK K J :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => abs_sub_comm _ _

def replacement (n B d t : ℝ) := 2*t^3*n/d + (t^3)⁻¹*B / (3*d^3)

theorem Repairs.smooth {b : ℝ} (h : Repairs J η b) (hd : 0 < d) (ht : 0 < t)
    (f : V → ℝ) :
    ∃ p, value J η d p ≤ value J η d f + t*(3*Fintype.card V) ∧
      t*edges J p ≤ 3*t*b + 12*replacement (Fintype.card V) b d t := by
  obtain ⟨a,ha,haf⟩ := small_value h.symm hd h.color f
  obtain ⟨p,hp,hm⟩ := exists_min_image (options a)
    (fun p => value J η d p + t*edges J p) ⟨a,initial a⟩
  refine ⟨p,?_,?_⟩
  · have hi : 0 ≤ edges J p := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    linarith only [haf,hm a (initial a),mul_nonneg ht.le hi,
      mul_le_mul_of_nonneg_left (h.bound a ha) ht.le]
  obtain ⟨K,L,hk,hb,hl,hc,hs,hr⟩ := h.strip p
  have hq := ha.inherit hp
  obtain ⟨z,hz0,hz,he,hf⟩ := flatten hk hb hl hd ht hq
  have hv := value_cost h.color hz h.symm hk d
  have hw := value_cost h.color hq hk h.symm d
  rw [distK_symm] at hw
  have hcost : distK (freeK J d) (freeK K d) ≤ replacement (Fintype.card V) b d t :=
    (kernel_diff h.symm hk hd (pow_pos ht 3)).trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)))
  have hz' : z ∈ options a := by
    rw [available]
    intro i
    obtain ⟨k,_,hk'⟩ := mem_image.mp (available.mp hz0 i)
    rw [← hk']
    exact available.mp hp k
  linarith only [hm z hz',he,hv,hw,hcost,mul_le_mul_of_nonneg_left (hr z hz hf) ht.le,
    mul_le_mul_of_nonneg_left hs ht.le]

end Mirror

end Kondo
