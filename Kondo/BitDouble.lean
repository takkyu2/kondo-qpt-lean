module

public import Kondo.BitHalf
public import Kondo.BitBlock

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T U I : Type} [Fintype T] [Fintype U] [Fintype I] [DecidableEq I]
  {l r : U → T} (h : Function.Bijective (Sum.elim l r))

theorem kron_t {A B C D : Type} (L : Matrix A B ℝ) (M : Matrix C D ℝ) :
    (L ⊗ₖ M)ᵀ = Lᵀ ⊗ₖ Mᵀ := rfl

def doublePort (I : Type) [DecidableEq I] (l r : U → T) (x : Bits T) :=
  port I (x ∘ l) ⊗ₖ port I (x ∘ r)

include h in
theorem double_orth (x y : Bits T) :
    (doublePort I l r x)ᵀ * doublePort I l r y = if x=y then 1 else 0 := by
  rw [doublePort,kron_t,doublePort,← mul_kronecker_mul,port_id,port_id]
  by_cases he : x=y
  · subst y; simp
  rw [ite_eq_right he]
  split
  · rename_i hl
    have hn : x ∘ r ≠ y ∘ r := by
      intro hr
      apply he
      funext i
      obtain ⟨j,rfl⟩ := h.2 i
      cases j with
      | inl j => exact congrFun hl j
      | inr j => exact congrFun hr j
    simp [hn]
  simp

include h in
theorem switch_both (x : Bits T) (w : T → ℝ) :
    switches x w = switches (x ∘ l) (w ∘ l) * switches (x ∘ r) (w ∘ r) := by
  rw [switches,← Equiv.prod_comp (Equiv.ofBijective _ h),Fintype.prod_sum_type]
  rfl

theorem seed_double (I U : Type) [Fintype I] [DecidableEq I] [Fintype U] :
    let V := port I (down U) ⊗ₖ port I (down U)
    V * Vᵀ = seed U I := by
  dsimp only
  rw [kron_t,← mul_kronecker_mul,← vacuum,seed]

end Pulse

end Kondo
