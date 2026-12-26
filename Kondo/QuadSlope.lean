module

public import Kondo.QuadStrip
public import Kondo.QuadBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

namespace Quad

variable {V : Type} [Fintype V] {P : ℝ → Op V} {A B C : Op V}

theorem sandwich (h : Quad P A B C) (M N : Op V) :
    Quad (fun s => M * P s * N) (M*A*N) (M*B*N) (M*C*N) := by
  have hh := ((const M).mul h).mul (const N)
  simpa only [mul_zero,zero_mul,add_zero,zero_add] using! hh

theorem probe (h : Quad P A B C) (N : Op V) :
    Quad (fun s : ℝ => (1 + s • N)ᵀ * P s * (1 + s • N)) A (A*N + B + Nᵀ*A)
      ((B + Nᵀ*A)*N + (C+Nᵀ*B)) := by
  have hh := ((affine 1 Nᵀ).mul h).mul (affine 1 N)
  simpa only [transpose_add,transpose_smul,transpose_one,zero_mul,mul_zero,add_zero,zero_add,
    one_mul,mul_one,add_assoc] using! hh

end Quad

end Pulse

end Kondo
