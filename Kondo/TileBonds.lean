module

public import Kondo.TileCopy
public import Kondo.CapState
public import Kondo.ProbePoint
public import Kondo.CubeOrbit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

open Thermo

variable {V W D : Type} [Fintype V] [Fintype W] [Fintype D] {e : D × V ≃ W}
  {o p : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {A B : Op V}
  {g u h T : ℝ} {m n l : ℕ}

variable {ω : Op V →ₗ[ℝ] ℝ}

def obs (ω : Op V →ₗ[ℝ] ℝ) (i j : V) :=
  ∑ s : Bool, ω ((c (ordering V) i s)ᵀ * c (ordering V) j s)

theorem obs_le (hw : State ω) (i j : V) : |obs ω i j| ≤ 2 := by
  have he (i : V) (s : Bool) : c (ordering V) i s*(c (ordering V) i s)ᵀ+
      (c (ordering V) i s)ᵀ*c (ordering V) i s = 1 := by
    simpa using car_mixed (ordering V) (ordering_injective _) i i s s
  have ht (s : Bool) : |ω ((c (ordering V) i s)ᵀ * c (ordering V) j s)| ≤ 1 := by
    have h₁ := Cap.car (A:=(c (ordering V) i s)ᵀ) (by rw [transpose_transpose,add_comm,he])
    exact ((h₁.mul (Cap.car (he j s))).mean hw).trans (by norm_num)
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun s _ => ht s)).trans (by simp))

def eval (J : V → V → ℝ) (f : V → V → ℝ) := ∑ i, ∑ j, J i j * f i j

theorem eval_kinetic (ω : Op V →ₗ[ℝ] ℝ) (J : V → V → ℝ) :
    ω (kinetic (ordering V) J) = -eval J (obs ω) := by
  simp only [kinetic,map_neg,map_sum,map_smul,smul_eq_mul,eval,obs,Finset.mul_sum]

theorem eval_hopping (e : D × V ≃ W) (J : V → V → ℝ) (f : W → W → ℝ) :
    eval (hopping e J) f = ∑ d, eval J (fun i j => f (e (d,i)) (e (d,j))) := by
  rw [eval,sum_over e]
  refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_
  rw [sum_over e,sum_eq_single d]
  · simp only [hop_eq,↓reduceIte]
  · intro b _ hb; simp [hop_eq,Ne.symm hb]
  simp

theorem eval_cube (f : Cube m → Cube m → ℝ) :
    eval (cubeJ m) f = ∑ i, ∑ a, gauge i a.1 * f i (step i a) := by
  simp only [eval,cubeJ,bonds,Finset.sum_mul,ite_mul,zero_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp

end Tiling

end Kondo
