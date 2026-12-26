module

public import Kondo.PanelWall
public import Kondo.BitScale

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Clifford Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J L : V → V → ℝ} {η f b c : V → ℝ} {σ : W → ℝ}

variable {m n : ℕ}

def rail (m n : ℕ) : Panel m n → Panel m n → ℝ := netJ 0 1 - netJ 0 0

theorem rail_def (x y : Panel m n) :
    rail m n x y = if visit x 0 = y then netJ 0 1 x y else 0 := by
  by_cases h : visit x 0 = y
  · subst y
    simp [rail,netJ,bonds_at visit _ x (visit_inj x),Mirror.link]
  rw [ite_eq_right h,rail,Pi.sub_apply,Pi.sub_apply,sub_eq_zero,netJ,netJ,bonds,bonds]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a = 0
  · simp [ha,h]
  simp [Mirror.link,ha]

theorem rail_sub (i j : Panel m n) (h : rail m n i j ≠ 0) :
    rail m n i j = netJ 0 1 i j := by
  rw [rail_def] at h ⊢
  split at h <;> simp_all

theorem rail_sym (i j : Panel m n) : rail m n i j = rail m n j i := by
  simp only [rail,Pi.sub_apply,net_sym 0 1 i j,net_sym 0 0 i j]

theorem rail_tracks (x y : Panel m n) (h : rail m n x y ≠ 0) :
    Tracks (netJ 0 1) (rail m n) tint x y := by
  have hxy : visit x 0 = y := by
    by_contra hn
    simp [rail_def,hn] at h
  subst y
  obtain ⟨hj,W,l,r,σ,hw,hv,k,hk,hk'⟩ := tracks_visit x
  refine ⟨hj,W,l,r,σ,hw,⟨hw.sides,hw.sign,?_,?_,?_,hw.color⟩,k,hk,hk'⟩
  · intro i j
    simp only [rail,Pi.sub_apply,hw.inside,hv.inside,sub_mul]
  · intro i j hne
    simp [rail,hw.match' i j hne,hv.match' i j hne]
  intro i
  by_cases hi : rail m n (l i) (r i) = 0
  · simp [hi]
  rw [rail_sub _ _ hi]
  exact hw.cut i

end Pulse

end Kondo
