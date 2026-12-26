module

public import Kondo.ArcCount
public import Kondo.TripleRoot

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {N : ℕ} [NeZero N]

theorem weak_box {C : ℝ} {c : ℕ} (hg : 0 < g) (hs : 1 ≤ N * g)
    (hc : 0 < c) (hC : 0 ≤ C) (e : ZMod N → ZMod N → ℝ)
    (hx : ∀ i j, (arc ((c:ZMod N)*i):ℝ) ≤ C*N*e i j)
    (hy : ∀ i j, (arc ((c:ZMod N)*j):ℝ) ≤ C*N*e i j) :
    ∑ i, ∑ j, weak g (e i j) ≤ (2*(1+C)*(2*c)^2) * (N:ℝ)^2 := by
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    weak_tri hg hs _ _ (hx i j) (hy i j) hC).trans ?_
  simp only [← Finset.mul_sum,sum_add_distrib]
  have h1 := arc_tri (N := N) hc
  have h2 := h1
  rw [sum_comm] at h2
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (by positivity : 0 ≤ (1+C)*N)).trans_eq ?_
  ring

theorem honey_avg (hg : 0 < g) (hs : 1 ≤ N * g) :
    avg (fun k : ZMod N × ZMod N => weak g ‖honeyF k‖) ≤ 180 := by
  have hy (i j : ZMod N) : (arc (((3:ℕ):ZMod N)*j):ℝ) ≤
      (3/2)*N*‖honeyF (i,j)‖ := by
    rw [show honeyF (i,j) = honeyF (j,i) by simp only [honeyF]; ring]
    exact triple_arc j i
  have ht := weak_box hg hs (by decide : 0 < 3) (by norm_num : (0:ℝ) ≤ 3/2)
    (fun i j => ‖honeyF (i,j)‖) triple_arc hy
  rw [avg,Fintype.sum_prod_type,div_le_iff₀ (by positivity)]
  refine ht.trans_eq ?_
  rw [Fintype.card_prod,ZMod.card]
  push_cast
  ring

theorem honey_free_size (L : ℕ) (hg : 0 < g) (hs : 1 ≤ ((L:ℝ)+3)*g) :
    FreeSize (honeyJ L) g 180 := by
  have hh : 1 ≤ ((↑(L+3):ℝ))*g := by push_cast; exact hs
  exact fun i => (honey_modes i).bound honey_symm hg (honey_avg hg hh)

end DOS

end Kondo
