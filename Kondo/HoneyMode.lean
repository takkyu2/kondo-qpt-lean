module

public import Kondo.PhaseZ

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {N : ℕ} [NeZero N]

def honeyF (k : ZMod N × ZMod N) := 1 + root k.1 + root k.2

def honeyWave (x : ZMod N × ZMod N) (p : Bool) (k : ZMod N × ZMod N)
    (y : Bool × ZMod N × ZMod N) :=
  if y.1 = p then standing k.1 x.1 y.2.1 * standing k.2 x.2 y.2.2 else 0

variable {L : ℕ}

theorem honey_hop (x : ZMod (L+3) × ZMod (L+3)) (p : Bool)
    (k : ZMod (L+3) × ZMod (L+3)) :
    hopping (honeyJ L) *ᵥ honeyWave x p k =
      (if p then conj (honeyF k) else honeyF k) • honeyWave x (!p) k := by
  funext y
  rw [honeyJ,bonds_action,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul]
  rcases y with ⟨q,i,j⟩
  cases p <;> cases q <;>
    simp [honeyStep,honeyWave,honeyF,standing_shift] <;> ring

theorem honey_squared (x : Honey L) (k : ZMod (L+3) × ZMod (L+3)) :
    hopping (honeyJ L) *ᵥ (hopping (honeyJ L) *ᵥ honeyWave x.2 x.1 k) =
      ((‖honeyF k‖:ℂ)^2) • honeyWave x.2 x.1 k := by
  rw [honey_hop,Matrix.mulVec_smul,honey_hop,smul_smul,Bool.not_not]
  have h : honeyF k * conj (honeyF k) = (‖honeyF k‖:ℂ)^2 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  cases x.1 <;> simp [h,mul_comm (conj _)]

theorem honey_modes (x : Honey L) :
    Modes (honeyJ L) x (fun k => ‖honeyF k‖) (honeyWave x.2 x.1) := by
  refine ⟨fun _ => norm_nonneg _,?_,?_,honey_squared x⟩
  · intro k
    simp [honeyWave,standing]
  intro y
  rw [Fintype.sum_prod_type]
  rcases x with ⟨p,x₁,x₂⟩
  rcases y with ⟨q,y₁,y₂⟩
  by_cases he : q = p
  · subst q
    simp only [honeyWave,↓reduceIte,← Finset.mul_sum,standing_sum,← Finset.sum_mul,
      Fintype.card_prod,ZMod.card,Prod.mk.injEq,true_and]
    by_cases h1 : y₁ = x₁ <;> by_cases h2 : y₂ = x₂ <;> simp [h1,h2]
  simp [honeyWave,he]

end DOS

end Kondo
