module

public import Kondo.BlochEigen

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bloch

open Real DOS Diffusion
open scoped ComplexConjugate

variable {N L : ℕ} [NeZero N] {x y a b z u v : ℂ} {s d g r t : ℝ}

variable {v : Honey L → ℝ}

theorem sum_plane (v : Honey L → ℝ) (i : Honey L) :
    (∑ k, plane k (lift v k) i) = Fintype.card (Point L) * (v i:ℂ) := by
  simp only [proj]
  rw [sum_comm]
  simp only [← Finset.sum_mul,← phase_neg,phase_sum,neg_eq_zero,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,↓reduceIte,shiftBy,add_zero]

theorem choose (h : v ≠ 0) : ∃ k, 0 < ‖lift v k false‖^2+‖lift v k true‖^2 := by
  by_contra! hn
  apply h
  ext i
  have hh (k : Point L) : plane k (lift v k) i = 0 := by
    have he : ‖lift v k false‖=0 ∧ ‖lift v k true‖=0 := by
      constructor <;> nlinarith only [hn k,sq_nonneg ‖lift v k false‖,sq_nonneg ‖lift v k true‖]
    simp only [norm_eq_zero] at he
    unfold plane
    cases i.1 <;> simp [he]
  have he := sum_plane v i
  rw [sum_eq_zero (fun i _ => hh i)] at he
  have hv := (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact Complex.ofReal_eq_zero.mp hv

theorem lift_four (v : Honey L → ℝ) (k : Point L) (p : Bool) :
    lift v k p = honeyWave 0 p (-k) ⬝ᵥ (fun i => (v i:ℂ)) := by
  cases p <;> simp [lift,dotProduct,Fintype.sum_prod_type,honeyWave,
    standing,phase,neg_mul]

theorem square_eigen (he : (Trinomial.walk L)^2 *ᵥ v = r • v) (k : Point L) (p : Bool) :
    ‖honeyF k‖^2 * lift v k p = 9*(r:ℂ)*lift v k p := by
  have hn : honeyF (-k) = conj (honeyF k) := by simp [honeyF]
  let A := hopping (honeyJ L)
  have ht : Aᵀ = A := by ext i j; simp [A,hopping,honey_symm j i]
  let z := fun i => (v i:ℂ)
  have hh : A *ᵥ (A *ᵥ z) = (9*(r:ℂ)) • z := by
    rw [Trinomial.walk,smul_pow,smul_mulVec,sq (Matrix.of _),← mulVec_mulVec] at he
    have hf : Matrix.of (honeyJ L) *ᵥ (Matrix.of (honeyJ L) *ᵥ v) = (9*r) • v := by
      ext i
      have hy := congrFun he i
      simp only [Pi.smul_apply,smul_eq_mul] at hy ⊢
      linarith only [hy]
    ext i
    simpa [z,A,hopping,mulVec,dotProduct] using congrArg Complex.ofReal (congrFun hf i)
  have hw := congrArg (fun f => honeyWave 0 p (-k) ⬝ᵥ f) hh
  have hy := honey_squared (L := L) (p,0) (-k)
  rw [hn,Complex.norm_conj] at hy
  rw [dotProduct_mulVec,← mulVec_transpose,ht,dotProduct_mulVec,← mulVec_transpose,ht,
    hy,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hw
  rw [lift_four]
  exact hw

end Bloch

end Kondo
