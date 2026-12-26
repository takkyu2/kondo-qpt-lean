module

public import Kondo.HotTwirl
public import Kondo.HotAcross

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

theorem against (o : V → ℕ) (i : V) (X : Op V) (d : Orb) (σ : Signs) :
    (step o i d σ)ᵀ * X * step o i d σ =
      ∑ a, ∑ b, (signBit (σ a) * signBit (σ b)) •
        (tile o i (slide d a) a * X * tile o i b (slide d b)) := by
  rw [step,Matrix.transpose_sum,Finset.sum_mul,Finset.sum_mul]
  simp only [transpose_smul,tile_tr,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [mul_comm]

theorem cancel_signs (o : V → ℕ) (i : V) (X : Op V) (d : Orb) :
    ∑ σ, (step o i d σ)ᵀ * X * step o i d σ =
      (Fintype.card Signs : ℝ) • ∑ a, tile o i (slide d a) a * X * tile o i a (slide d a) := by
  simp only [against]
  rw [sum_comm,Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp only [← Finset.sum_smul,signs_orthogonal]
  rw [sum_eq_single a]
  · rw [ite_eq_left rfl]
  · intro b _ h
    rw [ite_eq_right (Ne.symm h),zero_smul]
  simp

abbrev Keys := Orb × Signs

def U (o : V → ℕ) (i : V) (k : Keys) := step o i k.1 k.2

theorem mix (o : V → ℕ) (i : V) (X : Op V) :
    ∑ k, (U o i k)ᵀ * X * U o i k = (Fintype.card Signs : ℝ) • reduced o i X := by
  rw [Fintype.sum_prod_type]
  simp only [U,cancel_signs,← Finset.smul_sum]
  rw [sum_comm,reduced]
  refine congrArg (fun Z : Op V => (Fintype.card Signs : ℝ) • Z) ?_
  refine sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ (Equiv.sum_comp (shift a) (fun b => tile o i b a * X * tile o i a b))
  exact sum_congr rfl fun d _ => by rw [slide_comm d a]; rfl

end Hot

end Kondo
