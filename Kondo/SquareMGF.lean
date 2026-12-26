module

public import Kondo.SquarePrice
public import Kondo.SquareLaw
public import Kondo.SquareSelect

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

theorem Region.generate (d : Region g u T) {f : Cube m → ℝ} (hp : ∀ i, f i*f i = 1)
    (hs : 0 < s) (hl : s ≤ g) {r : ℝ}
    (he : (1024+g/T)*s^2*(Fintype.card (Cube m):ℝ) ≤ r) (c : Bool) :
    let A := H (ordering _) (cubeJ m) g u
    gibbs A T c (diagonal fun i => Real.exp (2*s*value f i - r)) ≤
      (Fintype.card (Cube m):ℝ)+1 := by
  intro A
  obtain ⟨σ,δ,hδ,k⟩ := d.calm
  have hg := k.pos
  have ht := k.temp
  have hl' : s ≤ 1 := by linarith only [hl,hδ,k.cap]
  have hh : 2*T*s ≤ 2^23*g*T := by
    linarith only [mul_le_mul_of_nonneg_left hl ht.le,mul_pos hg ht]
  have hx := d.field hp (by positivity) hh
  dsimp only at hx
  rw [show 256*(2*T*s)/T = 512*s by field_simp;ring] at hx
  have hr := insert_ratio (ordering_injective _) cube_symm (cube_bip m) hg.le k.nn ht f 0
  simp only [zero_smul,sub_zero] at hr
  apply sector (cube_finite m g u hg k.nn) (H_trans _ _ _ _ cube_symm) c hr
    (fun _ => (Real.exp_pos _).le)
  apply envelope_law cube_symm _ hg.le u ht hp hs.le hl'
  have hb := mul_le_mul_of_nonneg_left he ht.le
  rw [← mul_assoc,← mul_assoc,mul_add,mul_div_cancel₀ _ ht.ne'] at hb
  linarith only [hx,hb]

theorem hat (c : Bool) (d : Region g u T) {f : Cube m → ℝ} (hp : ∀ i, f i*f i = 1)
    (hs : 0 < s) (hl : s ≤ g) {r : ℝ}
    (he : (1024+g/T)*s^2*(Fintype.card (Cube m):ℝ) ≤ r)
    (hr : Real.log ((Fintype.card (Cube m):ℝ)+1) ≤ r) :
    let A := H (ordering _) (cubeJ m) g u
    gibbs A T c (diagonal fun i => Real.exp (2*s*value f i - 2*r)) ≤ 1 := by
  intro A
  have hv : diagonal (fun i => Real.exp (2*s*value f i - 2*r)) =
      Real.exp (-r) • diagonal (fun i => Real.exp (2*s*value f i - r)) := by
    rw [← diagonal_smul]
    congr 1
    funext i
    rw [Pi.smul_apply,smul_eq_mul,← Real.exp_add]
    congr 1
    ring
  rw [hv,map_smul,smul_eq_mul]
  have he' := (Real.log_le_iff_le_exp (by positivity)).mp hr
  exact (mul_le_mul_of_nonneg_left ((d.generate hp hs hl he c).trans he')
    (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])

end Fluctuation

end Kondo
