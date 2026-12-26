module

public import Kondo.ProbeBatch

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Probe

open Kondo.Flow Polymer

variable {V I : Type} [Fintype V] {A B C D S X P H' : Op V}
  {a b t d k q : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

open Growth
variable {o : V → ℕ} {J : V → V → ℝ} {η f : V → ℝ} {i j : V}
  {g u δ : ℝ} {n m : ℕ} {R U : Finset V}

variable {F : V × V → ℝ} {x : ℝ}

theorem scale_cost (J : V → V → ℝ) (F : V × V → ℝ) (x : ℝ) :
    Arrows.cost J (x • F) = x^2 * Arrows.cost J F := by
  simp only [Arrows.cost,Arrows.row,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem scale_source (J : V → V → ℝ) (η : V → ℝ) (F : V × V → ℝ) (x : ℝ) :
    Arrows.source J η (x • F) = x • Arrows.source J η F := by
  funext i
  simp only [Arrows.source,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Sample.scale (h : Sample J η k U F f) (h1 : k ≤ d) (h2 : |x| * k ≤ d) :
    Sample J η d U (x • F) f := by
  refine ⟨h.width.trans h1,?_,?_,?_,?_,h.rel,h.size.trans h1⟩
  · intro i j
    simp only [Pi.smul_apply,smul_eq_mul,h.skew i j,mul_neg]
  · intro y
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.bound y) (abs_nonneg _)).trans h2
  · intro y hy
    exact h.start y (fun he => hy (by simp [he]))
  rw [scale_source]
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h.mass (abs_nonneg _)).trans h2

theorem scale_test (A : Op V) (o : V → ℕ) (a : ℝ) (ω : Op V →ₗ[ℝ] ℝ) (v f : V → ℝ) (x : ℝ) :
    test A o a ω (x • v) f = 2*x*ω (Pulse.plane A o a v*M f) - a*dirichlet A ω (M f) := by
  have hl : Pulse.plane A o a (x • v) = x • Pulse.plane A o a v := by
    simp only [Pulse.plane,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
  rw [test,hl,smul_mul_assoc,map_smul,smul_eq_mul,mul_assoc]

end Probe

end Kondo
