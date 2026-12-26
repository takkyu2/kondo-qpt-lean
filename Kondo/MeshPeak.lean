module

public import Kondo.Bare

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

/-- A two-component maximum principle. The right hand side controls one
directional difference at a point of maximal combined squared length. -/
def Peak (Ω D : Matrix I I ℝ) : Prop :=
  ∀ (u v : I → ℝ) i, (∀ j, u j ^ 2 + v j ^ 2 ≤ u i ^ 2 + v i ^ 2) →
    ((D *ᵥ u) i)^2 ≤ 2*(u i * (Ω *ᵥ u) i + v i * (Ω *ᵥ v) i)

def mass (Ω : Matrix I I ℝ) (s : ℝ) := Ω + s^2 • (1 : Matrix I I ℝ)
def green (Ω : Matrix I I ℝ) (s : ℝ) := (mass Ω s)⁻¹

theorem mass_vec (Ω : Matrix I I ℝ) (s : ℝ) (u : I → ℝ) (i : I) :
    (mass Ω s *ᵥ u) i = (Ω *ᵥ u) i + s^2*u i := by
  rw [mass,Matrix.add_mulVec,Matrix.smul_mulVec,one_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem Peak.invert (p : Peak Ω D) (hs : 0 < s) : IsUnit (mass Ω s).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro u v h
  let w := u-v
  have hz : mass Ω s *ᵥ w = 0 := by simp [w,Matrix.mulVec_sub,h]
  funext j
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun x => w x ^ 2) ⟨j,mem_univ _⟩
  have hc := (sq_nonneg _).trans (p w 0 i (by simpa using fun x => hi x (mem_univ _)))
  have he := congrFun hz i
  rw [mass_vec,Pi.zero_apply] at he
  simp only [Pi.zero_apply,zero_mul,add_zero] at hc
  have hw : w i = 0 := by
    by_contra hn
    have hq := mul_pos (sq_pos_of_pos hs) (sq_pos_of_ne_zero hn)
    nlinarith only [hc,hq,congrArg (fun t => w i * t) he]
  have hh := hi j (mem_univ _)
  rw [hw] at hh
  exact sub_eq_zero.mp (show w j = 0 by nlinarith)

theorem Peak.right (p : Peak Ω D) (hs : 0 < s) : mass Ω s * green Ω s = 1 :=
  Matrix.mul_nonsing_inv _ (p.invert hs)

theorem Peak.left (p : Peak Ω D) (hs : 0 < s) : green Ω s * mass Ω s = 1 :=
  Matrix.nonsing_inv_mul _ (p.invert hs)

theorem Peak.solve (p : Peak Ω D) (hs : 0 < s) (f : I → ℝ) (i : I) :
    (Ω *ᵥ (green Ω s *ᵥ f)) i = f i - s^2*(green Ω s *ᵥ f) i := by
  rw [eq_sub_iff_add_eq,← mass_vec,mulVec_mulVec,p.right hs,one_mulVec]

end Mesh

end Kondo
