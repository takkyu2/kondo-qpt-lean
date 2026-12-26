module

public import Kondo.HoneyMode

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Trinomial

open Real

variable {n k : ℕ} {x y z : ℝ}

theorem combine {N K A B C D : ℝ}
    (ha : N^2*B = (N-K)^2*A) (hb : (N-1)^2*C = (N-1-K)^2*B)
    (hc : (K+1)^3*D = 2*(2*K+1)*(N-K)^2*A) :
    N^2*(N^2*A-(10*N*(N-1)+3)*B+9*(N-1)^2*C) =
      (K+1)^3*(3*(K+1)-4*N)*D-K^3*(3*K-4*N)*A := by
  linear_combination (9*(N-1-K)^2-(10*N*(N-1)+3)) * ha +
    9*N^2 * hb - (3*(K+1)-4*N) * hc

end Trinomial

end Kondo
