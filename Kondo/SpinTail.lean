module

public import Kondo.Coarse

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {ω : Op V →ₗ[ℝ] ℝ} {g u d : ℝ}

def zz (ω : Op V →ₗ[ℝ] ℝ) (i j : V) : ℝ := ω (atSite i locZ * atSite j locZ)

theorem State.zz_self (h : State ω) (i : V) : zz ω i i = 1/4 := by
  rw [zz,← lift_mul,z_square,lift_smul,lift_one,map_smul,h.1,smul_eq_mul,mul_one]

theorem State.zz_abs (h : State ω) (i j : V) : |zz ω i j| ≤ 1/4 := by
  have he := h.cs (atSite i locZ) (atSite j locZ)
  rw [lift_transpose,lift_transpose,z_trans] at he
  change zz ω i j ^ 2 ≤ zz ω i i * zz ω j j at he
  rw [h.zz_self,h.zz_self] at he
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 1/4)
  rw [sq_abs,sq (1/4:ℝ)]
  exact he

theorem zz_profile (i : V) (ω : Op V →ₗ[ℝ] ℝ) :
    ω (atSite i locZ * M (zz ω i)) = ∑ j, zz ω i j ^ 2 := by
  simp only [M,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,zz,sq]

/-- A row of local spin correlations has a volume-independent ℓ² bound.
The magnetic profile is chosen to be the row itself. -/
theorem gap_row (o : V → ℕ) (J : V → V → ℝ) (g : ℝ)
    (hs : ∀ i j, J i j = J j i) (hg : 0 ≤ g)
    (hi : Insulator (H o J g u) d u) (h : Ground (H o J g u) ω) (i : V) :
    (∑ j, zz ω i j ^ 2) ≤ g / (16*d) := by
  have ht := h.1.1.cs (atSite i locZ) (M (zz ω i))
  rw [lift_transpose,z_trans,M_trans,zz_profile,
    (show ω (atSite i locZ * atSite i locZ) = 1/4 from h.1.1.zz_self _)] at ht
  have hh := (gap_magnetic o J g hs hg hi (zz ω i) h).2
  have hp : 0 < ∑ j, zz ω i j ^ 2 := by
    apply sum_pos' (fun _ _ => sq_nonneg _)
    exact ⟨i,mem_univ _,by rw [h.1.1.zz_self]; norm_num⟩
  have hd := hi.1
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_le_mul_of_nonneg_left ht hd.le]

end Kondo
