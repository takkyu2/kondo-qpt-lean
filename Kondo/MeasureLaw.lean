module

public import Kondo.Meter
public import Kondo.Floor

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix NNReal
open MeasureTheory ProbabilityTheory Real

namespace Kondo

namespace Readout

variable {I : Type} [Fintype I] {V : Type} [Fintype V] {T : Type} [Fintype T]
  {η : V → ℝ} {K : V → V → ℝ}
  {F G : T → V → ℝ} {v : Config V → ℝ} {ω : Op V →ₗ[ℝ] ℝ}

theorem bound (hk : ∀ i j, K i j = K j i) (hw : State ω) (hi : Isotropic ω)
    (F G : T → V → ℝ) {e : ℝ} (hc : ∀ f, e ≤ minEnergy (bentSpin K η f)) :
    ω (gain K η F G) ≤ ω (rkky K η) - e + damage F K η ω + ∑ k, fee K (G k) := by
  have hp (y : T → ℝ) : (rkky K η - e • (1 : Op V) +
      diagonal (fun x => adjusted K η x (drive G y))).PosSemidef := by
    have ht := Fold.ground_form (e := e) (bentSpin_trans K η (drive G y))
      (fun ρ hr => (hc _).trans (minEnergy_le _ hr))
    rw [bent_form] at ht
    convert ht using 1
    abel
  have hm := positive hw (full (read F η) (quad K η G) hp)
  have hg : diagonal (fun x => adjusted K η x (drive G (fun k => read F η k x)) +
      ∑ k, fee K (G k)) = -gain K η F G + (∑ k, fee K (G k)) • (1 : Op V) := by
    rw [← diagonal_add,diag_gain]
    congr 1
    ext i j
    by_cases he : i = j <;> simp [he]
  rw [hg] at hm
  simp only [map_add,map_sub,map_smul,map_neg,smul_eq_mul,wash_one,hw.1,mul_one,
    energy_change hk hi] at hm
  linarith

end Readout

theorem cube_measurement {T : Type} [Fintype T] (m : ℕ) (d : ℝ) (hd : 0 < d)
    (ω : Op (Cube m) →ₗ[ℝ] ℝ) (hw : State ω) (hi : Isotropic ω)
    (F G : T → Cube m → ℝ) :
    let K := freeK (cubeJ m) d
    ω (Readout.gain K cubeColor F G) ≤ ω (rkky K cubeColor) - minEnergy (rkky K cubeColor) +
      Readout.damage F K cubeColor ω + ∑ k, Readout.fee K (G k) := by
  exact Readout.bound (DOS.kernel_symmetric cube_symm _) hw hi F G (cube_gaussian m d hd)

end Kondo
