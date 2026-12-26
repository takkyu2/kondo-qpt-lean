module

public import Kondo.WindowGreen
public import Kondo.WindowMoments
public import Kondo.WindowMove

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Window

open Kondo.Cubic DOS Real Routes CWalk
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ} {u w f : Cube m → ℝ}

def scale (x : ℝ) := 5.616 + 11.31*x + 3.897*x^2 + 5.787*x^3 + 9.93*x^4

def regular (x : ℝ) := -0.1943 + 0.129*x + 0.0803*x^2 - 0.132*x^3
def budget (x : ℝ) := 0.3439 + regular x * (1-x)
def charge (x : ℝ) := if x=1 then 0 else 0.3439*(1-x)⁻¹ + regular x

theorem charge_price (h : Size m d) :
    τ (fun k : Cube m => charge (p d k)) ≤ 0.24582 := by
  have hv (k : Cube m) : charge (p d k) ≤
      0.3439*(1-p d k)⁻¹ + regular (p d k) + (if k=0 then 1 else 0 : ℝ) := by
    by_cases hk : k=0
    · have h₁ : p d (0:Cube m) = 1 := (hat_zero _).trans (P_ok h).2.2
      norm_num [hk,h₁,charge,regular]
    rw [charge,ite_eq_right (p_lt h hk).ne,ite_eq_right hk,add_zero]
  have hb := mono hv
  simp only [regular,add,mul,sub,const,M_zero h] at hb
  have h2 := moment2 h
  have h3 := M_nonneg h 3
  unfold M at h2 h3
  linarith only [hb,h2,h3,green h,zero_small h.box]

theorem scale_mean (h : Size m d) :
    τ (fun k : Cube m => scale (p d k)) ≤ 5.616 +
      3.897*0.1125+5.787*0.0067+9.93*0.0365 := by
  simp only [scale,add,mul,const,M_zero h]
  have h2 := moment2 h
  have h3 := moment3 h
  have h4 := moment4 h
  unfold M at h2 h3 h4
  linarith only [h2,h3,h4]

theorem scale_coeff (d : ℝ) (i : Cube m) (hi : i ≠ 0) :
    coeff (fun k => scale (p d k)) i =
      11.31 * power d 1 i + 3.897 * power d 2 i +
      5.787 * power d 3 i + 9.93 * power d 4 i := by
  have hz := power0 i
  rw [ite_eq_right hi] at hz
  simp only [coeff,one_mul] at hz
  simp only [scale,coeff,power,pow_one,add_mul,mul_assoc,add,mul,hz]
  ring

end Window

end Kondo
