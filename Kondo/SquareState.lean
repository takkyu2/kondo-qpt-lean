module

public import Kondo.DemandMeasure

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluctuation

open Kondo.Flow

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {A B : Op V} {g u T h s δ : ℝ} {m : ℕ}

def weighted (ω : Op V →ₗ[ℝ] ℝ) (D : Op V) : Op V →ₗ[ℝ] ℝ where
  toFun X := ω (D*X*D) / ω (D*D)
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul,map_add,add_div]
  map_smul' c X := by
    rw [Matrix.mul_smul,Matrix.smul_mul,map_smul,RingHom.id_apply,smul_eq_mul,
      smul_eq_mul,mul_div_assoc]

theorem tilted (hw : State ω) {D : Op V} (hd : Dᵀ = D) (hz : 0 < ω (D*D)) :
    State (weighted ω D) := by
  constructor
  · change ω (D*1*D)/ω (D*D) = _
    rw [mul_one,div_self hz.ne']
  constructor
  · intro A
    change ω (D*Aᵀ*D)/ω (D*D) = ω (D*A*D)/ω (D*D)
    rw [← hw.2.1 (D*A*D),transpose_mul,transpose_mul,hd,Matrix.mul_assoc]
  intro A
  change 0 ≤ ω (D*(Aᵀ*A)*D)/ω (D*D)
  apply div_nonneg _ hz.le
  have h := hw.2.2 (A*D)
  simpa only [transpose_mul,hd,Matrix.mul_assoc] using h

theorem weighted_bound (hw : State ω) {D : Op V} (hd : Dᵀ = D) (hz : 0 < ω (D*D))
    (o : V → ℕ) (J : V → V → ℝ) (hg : 0 ≤ g) (u : ℝ) (hp : ∀ i, η i*η i = 1) :
    ω (D*comm (M η) (comm (H o J g u) (M η))*D) ≤
      g/2 * (Fintype.card V:ℝ) * ω (D*D) := by
  have hh := f_sum_bound o J g u η hg (tilted hw hd hz)
  simp only [sq,hp,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  exact (div_le_iff₀ hz).mp hh

theorem positive_diag (hw : State ω) {d : Config V → ℝ} (hd : ∀ i, 0 < d i) :
    0 < ω (diagonal (fun i => d i^2)) := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image (univ : Finset (Config V))
    (fun i => d i^2) univ_nonempty
  have he := diag_le hw (f := fun _ => d x^2) (fun i => hmin i (mem_univ _))
  rw [diag_const hw] at he
  exact lt_of_lt_of_le (pow_pos (hd x) _) he

end Fluctuation

end Kondo
