module

public import Kondo.ReturnBin
public import Kondo.ReturnScalar

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Trinomial

open Real

variable {n k : ℕ} {x y z : ℝ}

theorem up_sq (n k : ℕ) :
    (n+1:ℝ)^2*paths n k = (n+1-(k:ℝ))^2*paths (n+1) k := by
  simpa only [paths,← mul_assoc,← mul_pow] using
    congrArg (fun r : ℝ => r^2*bin (2*k) k) (up n k)

theorem across (n k : ℕ) :
    (k+1:ℝ)^3 * paths n (k+1) = 2*(2*k+1:ℝ)*((n:ℝ)-k)^2*paths n k := by
  unfold paths
  rw [show (k+1:ℝ)^3 * (bin n (k+1)^2 * bin (2*(k+1)) (k+1)) =
    ((k+1:ℝ)*bin n (k+1))^2 * ((k+1:ℝ)*bin (2*(k+1)) (k+1)) by ring,
    right n k,center]
  ring

def boundary (n k : ℕ) : ℝ := (k:ℝ)^3*(3*k-4*n)*paths n k

theorem telescope (n k : ℕ) :
    (n+2:ℝ)^2*((n+2:ℝ)^2*paths (n+2) k -
      (10*(n+2:ℝ)*(n+1)+3)*paths (n+1) k+9*(n+1:ℝ)^2*paths n k) =
    boundary (n+2) (k+1) - boundary (n+2) k := by
  have ha := up_sq (n+1) k
  have hb := up_sq n k
  have hc := across (n+2) k
  push_cast at ha hc
  rw [show (n:ℝ)+1+1=n+2 by ring] at ha
  have hh := combine (N := n+2) (K := k) (C := paths n k) ha (by
    rw [show (n:ℝ)+2-1 = n+1 by ring]
    exact hb) hc
  simp only [boundary,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  rwa [show (n:ℝ)+2-1 = n+1 by ring] at hh

end Trinomial

end Kondo
