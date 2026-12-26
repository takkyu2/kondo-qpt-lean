module

public import Kondo.RippleKernel
public import Kondo.QuartDifference

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {g u dt β T σ δ a b r h η : ℝ}
  {c : Rates X V} {s : Spins π} {f₀ f : Obs X} {w : List X}
  {i : V} {z : List X}
variable [Fintype V] {N D : Type} [Fintype N] [Fintype D] {φ : X → ℝ}

theorem Calm.delta (d : Calm g u T σ δ) (hd : 0 < dt)
    (p : Propagators π F L 8192 σ dt (1/T)) (htie : ∀ x, F x x = -(1/2))
    (hj : ∀ x a, |J x a| ≤ dt*g/4)
    (hη : 0 < η) (hηg : η ≤ (δ*T/128)) (he : ∀ x, |φ x| ≤ dt*η)
    (hf₀ : Good s ∅ f₀) (hb : f₀ (blank X Mark) = 1)
    (A : Wick.Factor N (diagonalSpin L) (8192*σ))
    {q₀ : Field X → ℕ} (tri : Noise.Tri D (kernel F) q₀ 1) (hw : Surface w)
    (ha : scalar w J φ F L (dt*u) f₀ ≠ 0) (hz : scalar w J 0 F L (dt*u) f₀ ≠ 0)
    (hf : Good s {i} f) (hcf : Charged π {i} (spinTag none) f) :
    |mean w J φ F L (dt*u) f₀ f - mean w J 0 F L (dt*u) f₀ f| ≤ 512 * η / T := by
  let a := (scalar w J φ F L (dt*u) f₀)⁻¹
  let b := (scalar w J 0 F L (dt*u) f₀)⁻¹
  let z := compareFields hw J φ F L (dt*u) a b ((δ*T/128) / η)
  have hfld := d.range
  have hδ := d.dpos
  have ht := d.temp
  have hφ (q : Bool) (x : X) : |z.field q x| ≤ dt*(δ*T/128) := by
    cases q
    · change |((δ*T/128) / η) * φ x| ≤ _
      rw [abs_mul,abs_of_pos (by positivity : 0 < (δ*T/128) / η)]
      exact (mul_le_mul_of_nonneg_left (he x) (by positivity)).trans_eq (by field_simp)
    exact (he x).trans (mul_le_mul_of_nonneg_left hηg hd.le)
  have hu (f : Obs X) : z.val false f [] =
      (δ*T/128) / η * (mean w J φ F L (dt*u) f₀ f - mean w J 0 F L (dt*u) f₀ f) := by
    change (δ*T/128)/η * (a*scalar w J φ F L (dt*u) f - b*scalar w J 0 F L (dt*u) f) = _
    simp only [mean,a,b,div_eq_inv_mul]
  have hv (q : Bool) : |z.val q f₀ []| ≤ 1 := by
    cases q
    · simp [hu,mean,ha,hz]
    change |a * scalar w J φ F L (dt*u) f₀| ≤ 1
    simp [a,ha]
  have hz' : Law (dt*u) z := law_fields _ _ _ _ _ _ _ _ _
  obtain ⟨c,hc',hc⟩ := d.criterion hd p htie A hj hφ hz' (d.noise tri A)
  have hh := hc.probe hf₀ hb hv A.gram false hf hcf
  rw [hc',hu,abs_mul,abs_of_pos (by positivity : 0 < (δ*T/128)/η)] at hh
  rw [le_div_iff₀ ht]
  rw [div_mul_eq_mul_div,div_le_iff₀ hη] at hh
  apply le_of_mul_le_mul_left _ hδ
  linarith only [hh]

end Gas.Hub

end Kondo
