module

public import Kondo.JointSum
public import Kondo.JointBands

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Shoal

open Real DOS Readout Diffusion Trinomial

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {T B : Matrix V V ℝ}
  {e τ f η : V → ℝ} {ω : Op V →ₗ[ℝ] ℝ} {b c a h d D C L' : ℝ}
  {L n m : ℕ}

theorem spectral_sum (he : Eigen K U e) (hf : ∀ k, B *ᵥ U k = f k • U k) :
    ∑ k, f k = ∑ i, B i i := by
  simp_rw [← Joint.reconstruct he hf]
  rw [sum_comm]
  simp only [← Finset.mul_sum,he.1,ite_true,mul_one]

def step (K : V → V → ℝ) (D : ℝ) := Matrix.of fun i j => links K i j/D
def val (e D : ℝ) := 1-e/D

theorem action (he : Eigen K U e) (hD : 0 < D) (hk : ∀ i, degree K i = D) (k : V) :
    step K D *ᵥ U k = val (e k) D • U k := by
  funext i
  simp only [Matrix.mulVec,dotProduct,step,Matrix.of_apply,div_mul_eq_mul_div,
    ← Finset.sum_div,← he.links,hk,Pi.smul_apply,smul_eq_mul,val]
  field_simp

theorem val_trace (he : Eigen K U e) (hD : 0 < D) (hk : ∀ i, degree K i = D) :
    ∑ k, val (e k) D = 0 := by
  rw [spectral_sum he (action he hD hk)]
  simp [step,links]

theorem val_sq (he : Eigen K U e) (hD : 0 < D) (hk : ∀ i, degree K i = D)
    (hs : ∀ i j, K i j = K j i) (hu : ∀ i, (∑ j, links K i j ^ 2) ≤ b * D^2) :
    ∑ k, val (e k) D ^ 2 ≤ b*Fintype.card V := by
  have hv (k : V) : (step K D * step K D) *ᵥ U k = (val (e k) D)^2 • U k := by
    rw [← mulVec_mulVec,action he hD hk,mulVec_smul,action he hD hk,smul_smul,sq]
  rw [spectral_sum he hv,mul_comm,← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro i _
  have hl (j : V) : links K j i = links K i j := by simp only [links,hs j i,eq_comm (a := j)]
  simp only [Matrix.mul_apply,step,Matrix.of_apply,hl,← sq,div_pow,← Finset.sum_div]
  exact (div_le_iff₀ (by positivity)).mpr (hu i)

end Shoal

end Kondo
