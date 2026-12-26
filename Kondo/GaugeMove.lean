module

public import Kondo.Orbit

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {m : ℕ}

theorem stagger_add (x y : Period m) : stagger (x+y) = stagger x * stagger y := by
  let f := ZMod.castHom (show 2 ∣ 4*m+6 by omega) (ZMod 2)
  have he (t : Period m) : stagger t = if f t = 0 then 1 else -1 := by
    have hc : f t = (t.val : ZMod 2) := by rw [← map_natCast f,ZMod.natCast_zmod_val]
    simp only [stagger,hc,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  have hp (a b : ZMod 2) : a+b = 0 ↔ a = b := by revert a b; decide
  have hh (a b : ZMod 2) (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by revert a b; decide
  rw [he,he,he,map_add]
  by_cases hx : f x = 0
  · simp [hx]
  by_cases hy : f y = 0
  · simp [hy]
  simp [hp,hy,hh _ _ hx hy]

theorem stagger_neg (x : Period m) : stagger (-x) = stagger x := by
  have he := stagger_add (-x) x
  rw [neg_add_cancel,show stagger (0:Period m) = 1 by simp [stagger]] at he
  exact mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (phase2 x)) (he.symm.trans (phase2 x).symm)

theorem gauge_shift (x y : Cube m) (a : Axis) : gauge (x+y) a = gauge x a * gauge y a := by
  simp only [gauge,Pi.add_apply,stagger_add,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by split <;> simp

theorem gauge_neg (x : Cube m) (a : Axis) : gauge (-x) a = gauge x a := by
  simp [gauge,stagger_neg]

/-- The sign of a magnetic translation or axis permutation obeys the
same parity rule as a change of Jordan-Wigner order. -/
def coordinates (x : Cube m) : Config Axis :=
  fun a => if (x a).val % 2 = 0 then 4 else 0

theorem coordinate_sign (x : Cube m) (a : Axis) : parity (coordinates x a) = stagger (x a) := by
  unfold coordinates stagger
  split <;> rfl

theorem coordinate_step (x : Cube m) (d : Axis × Bool) :
    coordinates (step x d) =
      @Function.update Axis (fun _ => Orb) (fun a b => Classical.propDecidable (a=b))
        (coordinates x) d.1 (coordinates (step x d) d.1) := by
  rw [show (fun a b : Axis => Classical.propDecidable (a=b)) =
    (inferInstance : DecidableEq Axis) from Subsingleton.elim _ _]
  funext a
  by_cases h : a = d.1
  · simp [h]
  rw [Function.update_of_ne h]
  simp [coordinates,coord_off x d h]

def axisNumber (a : Axis) := a.val

theorem axisNumber_inj : Function.Injective axisNumber := Fin.val_injective

theorem gauge_lead (x : Cube m) (a : Axis) : lead axisNumber a (coordinates x) = gauge x a := by
  unfold lead gauge
  simp only [coordinate_sign]
  rfl

def coordSign (σ : Equiv.Perm Axis) (θ : Axis → ℝ) (x : Cube m) :=
  diagonalSign axisNumber (axisNumber ∘ σ) θ (coordinates x)

theorem coordSign_sq (σ : Equiv.Perm Axis) {θ : Axis → ℝ} (hθ : ∀ a, θ a*θ a = 1)
    (x : Cube m) : coordSign σ θ x * coordSign σ θ x = 1 :=
  diagonalSign_sq _ _ _ hθ _

theorem coordSign_step (σ : Equiv.Perm Axis) {θ : Axis → ℝ} (hθ : ∀ a, θ a*θ a = 1)
    (x : Cube m) (d : Axis × Bool) :
    coordSign σ θ x * coordSign σ θ (step x d) =
      θ d.1 * (gauge x d.1 * gauge (move σ x) (σ d.1)) := by
  have hp : parity (coordinates x d.1) =
      signBit true * parity (coordinates (step x d) d.1) := by
    rw [coordinate_sign,coordinate_sign,coord_flip,sign_true,neg_one_mul,neg_neg]
  have hm : coordinates (move σ x) = move σ (coordinates x) := rfl
  unfold coordSign
  rw [coordinate_step]
  apply (wire_step axisNumber_inj (axisNumber_inj.comp σ.injective) hθ _ _ _ hp).trans
  rw [ite_eq_left rfl,gauge_lead,← lead_move,← hm,gauge_lead]

end Kondo
