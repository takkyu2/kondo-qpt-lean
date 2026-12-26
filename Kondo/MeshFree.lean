module

public import Kondo.MeshCombined
public import Kondo.MeshGuard
public import Kondo.MeshSlowSum
public import Kondo.TableSpin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {m n : ℕ} {dt T s : ℝ} {E : Levels (oneBody (cubeJ m))}

open Gas

theorem split_cube [NeZero n] (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (hs : 0 < s) (h : ∀ k, Near dt (E.e k))
    (u : Ready (clockD m n dt) (hop m n) (actual E n dt T) dt) :
    Split Prod.snd (raw dt (actual E n dt T)) 8192 s dt (1/T) := by
  have p := physical m hd hn
  let L := low (omega m n dt) (actual E n dt T) s
  refine ⟨raw dt L,?_,Slot (Cube m) n,inferInstance,⟨?_⟩⟩
  · constructor
    · intro i
      rw [slot_size];exact hn
    · exact high_bound hd hs (p.high_le u hs)
    · rintro ⟨i,x⟩ y
      rw [scaled_sum hd,slot_sum,slot_sum]
      obtain ⟨ha,hb⟩ := high_pinned ht hd hn hs h i x y
      exact (add_le_add ha hb).trans (by norm_num)
    · exact high_l2 hd (high_square ht hd hn hs h)
    · exact low_bound hd (by positivity : 0<1/T) (p.low_le u (by positivity) hs)
  exact factors hd hs (cut_rows E n hd hs) (filtered_cols ht hd hn hs h)

end Mesh

end Kondo
