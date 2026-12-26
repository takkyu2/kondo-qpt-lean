module

public import Kondo.WalkZone
public import Kondo.WalkPerm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Diffusion

open Real Trinomial

variable {V : Type} [Fintype V] [DecidableEq V] {J K : V → V → ℝ} {η f v w : V → ℝ}
  {T B P X Y : Matrix V V ℝ} {o : V → ℕ} {ω : Op V →ₗ[ℝ] ℝ}
  {a g C D ε k e r s t c : ℝ} {n m L : ℕ} {i j : V}

open Probe Growth

def size (n : ℕ) : ℝ := 4^(n+1) + 4^n + 4

theorem size_floor (n : ℕ) : 4 ≤ size n := by
  exact le_add_of_nonneg_left (by positivity)

theorem Graph.sign_abs (h : Graph J η T) (i : V) : |η i| = 1 := by
  nlinarith only [h.sign i,sq_abs (η i),abs_nonneg (η i)]

theorem Graph.mass (h : Graph J η T) (ht : Test J n i v) :
    (∑ j, |Arrows.source J η (field J v) j|) ≤ 4 := by
  rw [h.source]
  simp only [abs_mul,h.sign_abs,one_mul,sub_mulVec,one_mulVec,Pi.sub_apply]
  have ha : ∑ j, (T *ᵥ v) j = ∑ j, v j := by
    unfold Matrix.mulVec dotProduct
    rw [sum_comm]
    simp only [← Finset.sum_mul,h.cols,one_mul]
  have hb (j : V) : 0 ≤ (T *ᵥ v) j :=
    sum_nonneg fun k _ => mul_nonneg (h.prob.1 j k) (ht.1 k)
  refine (sum_le_sum fun j _ => (abs_sub _ _).trans_eq
    (congrArg₂ (· + ·) (abs_of_nonneg (ht.1 j)) (abs_of_nonneg (hb j)))).trans ?_
  rw [sum_add_distrib,ha]
  linarith only [ht.2.1]

theorem Graph.sample (h : Graph J η T) (ht : Test J n i v) (σ : Equiv.Perm V) :
    ∃ U, Probe.Sample J η (size n) U (field J v) (fun j => η j*v (σ j)) := by
  let S := ball J i n
  let Q := S.image σ.symm
  have hx := size_floor n
  refine ⟨ball J i (n+1) ∪ Q,?_,h.skew _,?_,fun y hy =>
    mem_union_left _ (h.start ht y hy),(h.mass ht).trans hx,?_,?_⟩
  · have h₁ := ball_size h.moves h.row i (n+1)
    have h₂ : (Q.card:ℝ) ≤ 4^n := (Nat.cast_le.mpr card_image_le).trans
      (ball_size h.moves h.row i n)
    apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [Nat.cast_add,size]
    linarith
  · have hb (j : V) : v j ≤ 2 :=
      (single_le_sum (fun i _ => ht.1 i) (mem_univ j)).trans ht.2.1
    intro y
    rw [field]
    split
    · rw [abs_zero]; linarith
    rw [abs_le]
    constructor <;> linarith only [ht.1 y.1,ht.1 y.2,hb y.1,hb y.2,hx]
  · intro j hj
    by_cases he : v (σ j) = 0
    · simp [he]
    exact False.elim (hj (mem_union_right _ (mem_image.mpr ⟨σ j,ht.2.2 _ he,σ.symm_apply_apply _⟩)))
  simp only [abs_mul,h.sign_abs,one_mul,abs_of_nonneg (ht.1 _),Equiv.sum_comp]
  linarith only [ht.2.1,hx]

end Diffusion

end Kondo
