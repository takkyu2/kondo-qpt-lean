module

public import Kondo.QuadBase

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

namespace Quad

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E]
    {P Q : ℝ → E} {A B C U V W : E}

theorem mul (h : Quad P A B C) (k : Quad Q U V W) :
    Quad (fun s => P s * Q s) (A*U) (A*V+B*U) (A*W+B*V+C*U) := by
  obtain ⟨D,hd,h0,he⟩ := h
  obtain ⟨L,hL,h1,hf⟩ := k
  refine ⟨fun s => A*L s+B*V+D s*U + s • (B*L s + D s*V) + s^2 • (D s*L s),
    by fun_prop, by simp [h0,h1],?_⟩
  intro s
  simp only [he,hf,add_mul,mul_add,smul_add,smul_mul_assoc,mul_smul_comm,
    ← mul_smul,sq,mul_assoc]
  abel

theorem unit (P : ℝ → E) : Quad (fun s => P s ^ 0) 1 0 0 := by
  simpa using (const (1:E))

end Quad

end Pulse

end Kondo
