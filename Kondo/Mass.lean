module

public import Kondo.Roots
public import Kondo.Bond

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {w : Pattern V → ℝ}
  {C : Table V} {A X : Op V} {r a : ℝ}

theorem cost_nn (I : Pattern V) : 0 ≤ cost I := by unfold cost; positivity

theorem card_active (I : Pattern V) : (active I).card = tCount I + qCount I := by
  have hh : active I = modes I 1 ∪ modes I 2 := by
    ext i
    simp only [active_mem,mem_union, mem_modes]
    generalize I i = a
    decide +revert
  rw [hh, card_union_of_disjoint]
  · rfl
  · simp [disjoint_left]; intro a ha; simp [ha]

theorem card_cost (I : Pattern V) : ((active I).card : ℝ) ≤ 4/3 * cost I := by
  rw [card_active,Nat.cast_add,cost]
  linarith [Nat.cast_nonneg (α := ℝ) (tCount I)]

def node (w : Pattern V → ℝ) (C : Table V) (i : V) : ℝ :=
  ∑ I ∈ hits i univ, w I * vacNorm (C I)

def rootMass (w : Pattern V → ℝ) (C : Table V) (i : V) : ℝ :=
  ∑ I ∈ hits i univ, cost I * w I * vacNorm (C I)

theorem node_cost (hw : Factor w) (C : Table V) (i : V) :
    node w C i ≤ 4/3 * rootMass w C i := by
  rw [rootMass,Finset.mul_sum]
  refine sum_le_sum fun I hi => ?_
  have hn : I ≠ 0 := by intro h; exact (mem_filter.mp hi).2 (by simp [h])
  have ht := mul_le_mul_of_nonneg_right (cost_pos hn) (mul_nonneg (hw.nn I) (vnorm_nn (C I)))
  linarith

theorem node_part (ho : Function.Injective o) (h : Cluster o C) (hw : Factor w)
    (i : V) (s : Finset (Pattern V)) :
    Control w (∑ I ∈ hits i s, C I) (node w C i) := by
  apply Control.mono hw (Control.sum hw _ (k := fun I => w I * vacNorm (C I))
    (fun I _ => (h.pure I).control ho hw))
  apply sum_le_sum_of_subset_of_nonneg
  · intro I hi
    exact mem_filter.mpr ⟨mem_univ I,(mem_filter.mp hi).2⟩
  · exact fun I _ _ => mul_nonneg (hw.nn I) (vnorm_nn _)

theorem Control.short (hw : Factor w) (hc : Control w A r) (hr : 0 ≤ r)
    (hn : A * A = 0) (hx : Control w X a) (ha : 0 ≤ a) :
    Control w (dress A X) ((1+r)^2 * a) := by
  rw [dress_short hn]
  have hm := (Control.one w).sub hw hc
  have hp := (Control.one w).add hw hc
  rw [show (1+r)^2 * a = (1+r)*a*(1+r) by ring]
  exact (hm.compose hx (by positivity)).compose hp (by positivity)

theorem control_dressed (ho : Function.Injective o) (h : Cluster o C) (hw : Factor w)
    (hr : 0 ≤ r) (hb : ∀ i, node w C i ≤ r)
    {i j : V} (hx : Exterior o {i,j} X) (hk : Control w X a) (ha : 0 ≤ a) :
    Control w (dressed C X) ((1+r)^4 * a) := by
  have hi : Control w (rooted C i) r := (node_part ho h hw i univ).mono hw (hb i)
  have hj : Control w (rightOnly C i j) r :=
    (node_part ho h hw j (avoids i univ)).mono hw (hb j)
  rw [dress_edge ho h hx, show (1+r)^4 * a = (1+r)^2 * ((1+r)^2 * a) by ring]
  exact hi.short hw hr (h.root_nil i) (hj.short hw hr (h.right_nil i j) hk ha) (by positivity)

end Kondo
