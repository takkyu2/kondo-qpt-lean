module

public import Kondo.BlochFour
public import Kondo.BlochCost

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

variable {V : Type} [Fintype V] {J : V → V → ℝ} {f : V → ℂ}

theorem on_mode (hj : ∀ i j, J i j = J j i) (hs : 0 < s)
    (he : hopping J *ᵥ (hopping J *ᵥ f) = ((r:ℂ)^2) • f) :
    ((s^2+r^2:ℝ):ℂ) • (freeR J s *ᵥ f) =
      (hopping J *ᵥ f) - (Complex.I*s) • f := by
  have ht : freeA J s *ᵥ ((hopping J *ᵥ f) - (Complex.I*s) • f) =
      ((s^2+r^2:ℝ):ℂ) • f := by
    change (((Complex.I*s) • (1:Matrix V V ℂ)+hopping J) *ᵥ _) = _
    rw [mulVec_sub,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,one_mulVec,
      mulVec_smul,he,smul_smul]
    ext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_pow]
    linear_combination -((s:ℂ)^2*f i)*Complex.I_sq
  rw [← mulVec_smul,← ht,mulVec_mulVec,free_left hj hs,one_mulVec]

def row (p q : Bool) (s : ℝ) (x : Point L) :=
  freeR (honeyJ L) s (p,0) (q,x)

theorem row_ft (p q : Bool) (k : Point L) (s : ℝ) :
    ft (row p q s) k = (freeR (honeyJ L) s *ᵥ honeyWave 0 q k) (p,0) := by
  cases q <;> simp [ft,row,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    honeyWave,standing,phase]

theorem row_value (p q : Bool) (k : Point L) (hs : 0 < s) :
    ft (row p q s) k =
      if p=q then diag s (honeyF k)
      else if q then off s (conj (honeyF k)) else off s (honeyF k) := by
  have he := congrFun (on_mode honey_symm hs (honey_squared (q,0) k)) (p,0)
  have hh : (den s (honeyF k):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (den_pos hs _).ne'
  rw [row_ft]
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,honey_hop] at he
  cases p <;> cases q <;>
    simp only [Bool.true_eq_false,Bool.false_eq_true,
      ↓reduceIte,diag,off,den_bar] <;> rw [eq_div_iff hh,mul_comm] <;>
      simpa [den,honeyWave,standing] using he

end Bloch

end Kondo
