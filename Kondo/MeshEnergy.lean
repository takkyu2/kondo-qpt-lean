module

public import Kondo.MeshPeak
public import Kondo.MeshNorm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {I : Type} [Fintype I] [DecidableEq I] {Ω D A B : Matrix I I ℝ}
  {f u v : I → ℝ} {s t r : ℝ}

theorem peak_sq {x y a d : ℝ} (h : d^2 ≤ 2*(x*(a-s^2*x)+y*(s*d-s^2*y))) :
    s^4*(x^2+y^2) ≤ a^2 := by
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg s),
    sq_nonneg (a-s^2*x),sq_nonneg (s*d-s^2*y)]

theorem Peak.energy (p : Peak Ω D) (hs : 0 < s) (f : I → ℝ) (j : I) :
    let u := green Ω s *ᵥ f
    let v := green Ω s *ᵥ (s • (D *ᵥ u))
    s^4*(u j^2+v j^2) ≤ ‖f‖^2 := by
  intro u v
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun x => u x^2+v x^2) ⟨j,mem_univ _⟩
  refine (mul_le_mul_of_nonneg_left (hi j (mem_univ _)) (by positivity : 0 ≤ s^4)).trans ?_
  apply le_trans (b := f i ^ 2)
  · apply peak_sq (d := (D *ᵥ u) i)
    have he := p u v i (fun x => hi x (mem_univ _))
    have hu : (Ω *ᵥ u) i = f i - s^2*u i := p.solve hs f i
    have hv : (Ω *ᵥ v) i = s*(D *ᵥ u) i - s^2*v i := p.solve hs _ i
    rwa [hu,hv] at he
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (at_le f i) _

theorem Peak.norm (p : Peak Ω D) (hs : 0 < s) : ‖green Ω s‖ ≤ 1/s^2 := by
  apply from_vec (by positivity)
  intro f j
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,sq_abs]
  have h := p.energy hs f j
  dsimp only at h
  nlinarith only [h,mul_nonneg (pow_nonneg hs.le 4) (sq_nonneg
    ((green Ω s *ᵥ (s • (D *ᵥ (green Ω s *ᵥ f)))) j))]

theorem Peak.double (p : Peak Ω D) (hs : 0 < s) : ‖green Ω s * D * green Ω s‖ ≤ 1/s^3 := by
  apply from_vec (by positivity)
  intro f j
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,sq_abs,← mulVec_mulVec,← mulVec_mulVec]
  have h := p.energy hs f j
  dsimp only at h
  rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul] at h
  nlinarith only [h,mul_nonneg (pow_nonneg hs.le 4) (sq_nonneg ((green Ω s *ᵥ f) j))]

end Mesh

end Kondo
