module

public import Kondo.MeshParse
public import Kondo.MeshSlow
public import Kondo.MeshFast

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {m n : ℕ} {dt T s : ℝ} {E : Levels (oneBody (cubeJ m))}

variable [NeZero n]

theorem cut_rows (E : Levels (oneBody (cubeJ m))) (n : ℕ) (hd : 0 < dt) (hs : 0 < s) :
    Rows (cut (omega m n dt) s) (4*(6*dt*s^3)) := by
  rw [cut_eq E n dt hs]
  exact parse_bound E _ (by positivity) fun k => smooth_square n hd hs (no_zero E k)

theorem filtered_cols (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (hs : 0 < s) (h : ∀ k, Near dt (E.e k)) :
    Rows (cut (omega m n dt) s * actual E n dt T)ᵀ (4*(4*dt*s)) := by
  rw [filtered_eq E n dt T hs,modal_trans]
  exact parse_bound E _ (by positivity) fun k => filtered_square ht hd hn hs (no_zero E k) (h k)

theorem high_square (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (hs : 0 < s) (h : ∀ k, Near dt (E.e k)) :
    let A := actual E n dt T - low (omega m n dt) (actual E n dt T) s
    Rows A (4*(16*dt)) ∧ Rows Aᵀ (4*(16*dt)) := by
  dsimp only
  rw [fast_eq E n dt T hs,modal_trans]
  have hu := fun k => fast_square ht hd hn hs (no_zero E k) (h k)
  exact ⟨parse_bound E _ (by positivity) fun k => (hu k).1,
    parse_bound E _ (by positivity) fun k => (hu k).2⟩

theorem high_pinned (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (hs : 0 < s) (h : ∀ k, Near dt (E.e k)) (i : Fin n) (x y : Cube m) :
    let A := actual E n dt T - low (omega m n dt) (actual E n dt T) s
    (∑ j, |A (i,x) (j,y)|) ≤ 4*8 ∧ (∑ j, |A (j,y) (i,x)|) ≤ 4*8 := by
  let F := fun k => fast n dt T s (E.e k)
  have hu (k) : schur (F k) ≤ 8*weight (E.e k) := fast_cost ht hd hn hs (no_zero E k) (h k)
  dsimp only
  rw [fast_eq E n dt T hs]
  constructor
  · exact pin_bound E F (by norm_num) hu i x y
  have hv (k) : schur (F k)ᵀ ≤ 8*weight (E.e k) := by rw [schur_sym];exact hu k
  have hh := pin_bound E (fun k => (F k)ᵀ) (by norm_num) hv i x y
  rw [← modal_trans] at hh
  exact hh

end Mesh

end Kondo
