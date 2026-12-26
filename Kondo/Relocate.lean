module

public import Kondo.Rewire

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V Y : Type} [Fintype V] {o : V → ℕ} {θ : V → ℝ}

def move (σ : Equiv.Perm V) : Equiv.Perm (V → Y) where
  toFun x := fun i => x (σ.symm i)
  invFun x := fun i => x (σ i)
  left_inv x := by ext; simp
  right_inv x := by ext; simp

omit [Fintype V] in
@[simp] theorem move_at (σ : Equiv.Perm V) (x : V → Y) (i : V) : move σ x (σ i) = x i :=
  congrArg x (σ.symm_apply_apply _)

omit [Fintype V] in
@[simp] theorem move_zero [Zero Y] (σ : Equiv.Perm V) : move σ (0 : V → Y) = 0 := rfl

omit [Fintype V] in
theorem move_update (σ : Equiv.Perm V) (i : V) (x : V → Y) (y : Y) :
    move σ (Function.update x i y) = Function.update (move σ x) (σ i) y := by
  funext j
  obtain ⟨k,rfl⟩ := σ.surjective j
  by_cases h : k = i <;> simp [h]

def relabel (σ : Equiv.Perm V) : Op V ≃ₐ[ℝ] Op V :=
  Matrix.reindexAlgEquiv ℝ ℝ (move σ)

theorem relabel_at (σ : Equiv.Perm V) (A : Op V) (x y : Config V) :
    relabel σ A (move σ x) (move σ y) = A x y := by
  simp [relabel,coe_reindexAlgEquiv,reindex_apply]

theorem lead_move (σ : Equiv.Perm V) (i : V) (x : Config V) :
    lead o (σ i) (move σ x) = lead (o ∘ σ) i x := by
  unfold lead
  rw [← Equiv.prod_comp σ (fun j => if o j < o (σ i) then parity (move σ x j) else 1)]
  simp

theorem relabel_place (σ : Equiv.Perm V) (i : V) (p : Bool) (A : Atom) :
    relabel σ (place (o ∘ σ) i p A) = place o (σ i) p A := by
  ext x y
  obtain ⟨x,rfl⟩ := (move σ).surjective x
  obtain ⟨y,rfl⟩ := (move σ).surjective y
  rw [relabel_at,place_entry,place_entry,move_at,move_at,← move_update,lead_move]
  simp only [(move σ).injective.eq_iff]

def invertBy (D : Op V) (hD : D*D = 1) : Op V ≃ₐ[ℝ] Op V :=
  AlgEquiv.ofLinearEquiv
    { toFun := fun A => D*A*D
      invFun := fun A => D*A*D
      left_inv := fun A => by
        change D*(D*A*D)*D = A
        rw [← mul_assoc,← mul_assoc,hD,one_mul,mul_assoc,hD,mul_one]
      right_inv := fun A => by
        change D*(D*A*D)*D = A
        rw [← mul_assoc,← mul_assoc,hD,one_mul,mul_assoc,hD,mul_one]
      map_add' := fun A B => by simp [mul_add,add_mul]
      map_smul' := fun t A => by simp }
    (by change D*1*D = 1; rw [mul_one,hD])
    (fun A B => by
      change D*(A*B)*D = D*A*D*(D*B*D)
      simp only [mul_assoc]
      rw [← mul_assoc D D, hD, one_mul])

theorem diagonalSign_id (o r : V → ℕ) (hθ : ∀ i, θ i * θ i = 1) :
    diagonal (diagonalSign o r θ) * diagonal (diagonalSign o r θ) = 1 := by
  rw [diagonal_mul_diagonal]
  simp_rw [diagonalSign_sq o r θ hθ]
  exact diagonal_one

def transport (o : V → ℕ) (σ : Equiv.Perm V) (hθ : ∀ i, θ i * θ i = 1) :
    Op V ≃ₐ[ℝ] Op V :=
  (invertBy _ (diagonalSign_id o (o ∘ σ) hθ)).trans (relabel σ)

theorem transport_trans (o : V → ℕ) (σ : Equiv.Perm V) (hθ : ∀ i, θ i * θ i = 1) (A : Op V) :
    transport o σ hθ Aᵀ = (transport o σ hθ A)ᵀ := by
  let D := diagonal (diagonalSign o (o ∘ σ) θ)
  change relabel σ (D*Aᵀ*D) = (relabel σ (D*A*D))ᵀ
  have ht : (D*A*D)ᵀ = D*Aᵀ*D := by simp [D,mul_assoc]
  rw [← ht]
  rfl

theorem transport_place (ho : Function.Injective o) (σ : Equiv.Perm V)
    (hθ : ∀ i, θ i * θ i = 1) (i : V) {p : Bool} {A : Atom} (ha : Graded p A) :
    transport o σ hθ (place o i p A) = (if p then θ i else 1) • place o (σ i) p A := by
  let D := diagonal (diagonalSign o (o ∘ σ) θ)
  change relabel σ (D*place o i p A*D) = _
  rw [show D*place o i p A*D = (if p then θ i else 1) • place (o ∘ σ) i p A from
    wire_place ho (ho.comp σ.injective) hθ i ha,map_smul,relabel_place]

end Kondo
