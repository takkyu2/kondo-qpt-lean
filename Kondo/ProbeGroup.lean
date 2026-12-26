module

public import Kondo.ProbeApprox
public import Kondo.ProbeSigns
public import Kondo.HoneyEdges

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

open Pulse
variable {s : Finset I} {F : I → V × V → ℝ}

def combined (F : I → V × V → ℝ) (s : Finset I) (w : I → Bool) (t : ℝ) (x : V × V) :=
  ∑ i ∈ s, sign (w i)*t * F i x

omit [Fintype V] in
theorem skew_sum (h : ∀ i, Arrows.Skew (F i)) (w : I → Bool) (t : ℝ) :
    Arrows.Skew (combined F s w t) := by
  intro i j
  simp only [combined,fun l => h l i j,mul_neg,sum_neg_distrib]

theorem inserted (A : Op V) (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (a t : ℝ)
    (F : I → V × V → ℝ) (s : Finset I) (w : I → Bool) :
    plane A o a (Arrows.source J η (combined F s w t)) =
      signed (fun i => t • plane A o a (Arrows.source J η (F i))) s w := by
  have he (x : V) : Arrows.source J η (combined F s w t) x =
      ∑ i ∈ s, (sign (w i)*t) * Arrows.source J η (F i) x := by
    simp only [Arrows.source,combined,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [plane,he,Finset.sum_smul,signed,Finset.smul_sum,smul_smul,mul_assoc]
  rw [sum_comm]

theorem sign_abs (w : Bool) : |sign w| = 1 := by cases w <;> norm_num [sign]

end Probe

end Kondo
