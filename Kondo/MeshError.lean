module

public import Kondo.MeshModalBound
public import Kondo.MeshMix
public import Kondo.MeshResidual
public import Kondo.MeshPhysical

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {m n : ℕ} {dt T s : ℝ} {E : Levels (oneBody (cubeJ m))}

def actual (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt T : ℝ) :=
  modal E (fun k => line n dt T (E.e k))

theorem modal_sub {V I : Type} [Fintype V] [DecidableEq V] {H : Matrix V V ℝ}
    (E : Levels H) (F G : V → Matrix I I ℝ) :
    modal E F - modal E G = modal E (fun k => F k - G k) := by
  ext i j
  simp [modal,mul_sub,Finset.sum_sub_distrib]

theorem actual_ready [NeZero n] (E : Levels (oneBody (cubeJ m))) (ht : 0 < T)
    (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (h₁ : (Fintype.card (Cube m):ℝ) * (∑ k, err (1/T) dt (E.e k)) ≤ 1)
    (h₂ : (Fintype.card (Cube m):ℝ) * (∑ k, lag (1/T) dt (E.e k)) ≤ 1) :
    Ready (clockD m n dt) (hop m n) (actual E n dt T) dt := by
  constructor
  · let A := (clockD m n dt + hop m n) * actual E n dt T
    have hu : schur (A-1) ≤ 1 := by
      unfold A clockD hop actual spatial
      rw [← modal_along E,← modal_across _ E,modal_add,modal_mul,← modal_one E,modal_sub]
      exact (modal_schur E _ (fun k => line_error ht hd hn (E.e k))).trans h₁
    have hv := schur_add (A-1) 1
    rw [sub_add_cancel,schur_one] at hv
    change schur A ≤ _
    linarith only [hu,hv]
  rw [clockD,actual,← modal_along E,modal_mul,modal_smul]
  exact (modal_schur E _ (fun k => line_lag ht hd hn (E.e k))).trans h₂

end Mesh

end Kondo
