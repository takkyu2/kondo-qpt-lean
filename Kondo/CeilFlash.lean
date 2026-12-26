module

public import Kondo.CeilPinned

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

open Kondo.Wick

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {r d e a m T : ℝ} {s : Spins π} {S R B : Finset V}
  {f : Obs X} {p : Tag} {W : List (Field X)} {i : V} {t : V → ℝ}
  {v : View J F L}

variable {c : Rates X V}

variable {α : Tag}

theorem Pinned.flash_bound (h : Pinned v s c r e m) (hu : Bounded v s r e m)
    (hr : 0 < r) (hm : 0 ≤ m) (hα : α ≠ 0) (q : Bool) (hw : (-1:ℝ)^W.length = e)
    (hf : flash c s B α S f 0 T) :
    |v.base q f W| ≤ m*r^W.length * vol S * T := by
  have := vol_pos S
  rcases hf with ⟨hg,hT|⟨R,hd,rfl,hq,hT⟩⟩
  · exact (hu q hg hw).trans (le_mul_of_one_le_right (by positivity) hT)
  rw [add_zero] at hq
  exact (h q hd hg hα hq hw).trans (by gcongr)

theorem Pinned.reset_bound (h : Pinned v s c r e m) (k : Stable c π r)
    (hm : 0 ≤ m) (q : Bool) (hw : (-1:ℝ)^W.length = e)
    (hd : Disjoint R B) (hf : Good s (R ∪ B) f)
    (hα : α ≠ 0) (hq : Charged π R α f) (hi : i ∈ R) :
    |v.base q (resetSite s i f) W| ≤ m*r^W.length * vol ((R ∪ B).erase i) * price c B R := by
  have he : (R ∪ B).erase i = (R.erase i) ∪ B := by
    have hn : i ∉ B := disjoint_left.mp hd hi
    ext j
    by_cases hj : j = i <;> simp [hj,hn]
  have hg := hf.resetSite i
  rw [he] at hg ⊢
  have hr := k.pos
  have hv := vol_pos (R.erase i ∪ B)
  refine (h q (Disjoint.mono_left (erase_subset i R) hd) hg hα (hq.reset s i) hw).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => (k.toll_pos _ _).le

theorem Bounded.raise (h : Bounded v s r e 1) (hr : 0 < r) (hm : 1 ≤ m) :
    Bounded v s r e m := by
  intro q S f W hf hw
  have := vol_pos S
  exact (h q hf hw).trans (by gcongr)

end Gas

end Kondo
