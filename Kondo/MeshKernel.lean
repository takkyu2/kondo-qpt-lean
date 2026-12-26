module

public import Kondo.MeshSmooth
public import Kondo.MeshError

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {m n : ℕ} {dt T s : ℝ} {E : Levels (oneBody (cubeJ m))}

theorem cut_eq (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt : ℝ) (hs : 0 < s) :
    cut (omega m n dt) s = modal E (fun k => smooth n dt s (E.e k)) := by
  rw [cut,omega,spatial,modal_green E dt hs (fold_peak m (0,true)),modal_smul]
  rfl

def filtered (n : ℕ) (dt T s e : ℝ) := smooth n dt s e * line n dt T e
def fast (n : ℕ) (dt T s e : ℝ) :=
  line n dt T e - smooth n dt s e * filtered n dt T s e

theorem filtered_eq (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt T : ℝ) (hs : 0 < s) :
    cut (omega m n dt) s * actual E n dt T =
      modal E (fun k => filtered n dt T s (E.e k)) := by
  rw [cut_eq E n dt hs,actual,modal_mul]
  rfl

theorem fast_eq (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt T : ℝ) (hs : 0 < s) :
    actual E n dt T - low (omega m n dt) (actual E n dt T) s =
      modal E (fun k => fast n dt T s (E.e k)) := by
  rw [low,filtered_eq E n dt T hs,cut_eq E n dt hs,actual,modal_mul,modal_sub]
  rfl

end Mesh

end Kondo
