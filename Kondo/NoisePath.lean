module

public import Kondo.NoiseDerivative
public import Kondo.NoiseTransport

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick

variable {I J D V : Type} {C : I → I → ℝ} {G H : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r s b m t : ℝ}

def path (p : J → I) (a : J → ℝ) (K : J → J → ℝ) (C : I → I → ℝ) (t : ℝ) (i j : J) :=
  K i j + (1-t^2)*(a i*a j*C (p i) (p j))

theorem path_deriv (p : J → I) (a : J → ℝ) (K : J → J → ℝ) (C : I → I → ℝ)
    (t : ℝ) (i j : J) :
    HasDerivAt (fun z => path p a K C z i j)
      (delta p a (fun k => t*a k) C i j) t := by
  have h := ((((hasDerivAt_id' t).pow 2).const_sub 1).mul_const
    (a i*a j*C (p i) (p j))).const_add (K i j)
  convert h using 1
  · rfl
  unfold delta
  norm_num
  ring

theorem trace_deriv (p : J → I) (a : J → ℝ) (K : J → J → ℝ)
    (hc : ∀ x y, C y x = -C x y) (hs : Skew G) (W : List J) (t : ℝ) :
    HasDerivAt (fun z => mix p (fun i => z*a i) (path p a K C z) W G)
      (flux p a (fun i => t*a i) (path p a K C t) C G W) t := by
  apply mix_deriv _ hc hs W _ (path_deriv p a K C t)
  exact fun i => by simpa using (hasDerivAt_id' t).mul_const (a i)

theorem path_one (p : J → I) (a : J → ℝ) (K : J → J → ℝ) (C : I → I → ℝ) :
    path p a K C 1 = K := by ext; simp [path]

theorem path_trivial (p : J → I) (a : J → ℝ) (K : J → J → ℝ) (t : ℝ) :
    path p a K (fun _ _ => 0) t = K := by ext; simp [path]

end Noise

end Kondo
