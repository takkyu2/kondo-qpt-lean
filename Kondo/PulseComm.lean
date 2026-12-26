module

public import Kondo.ConeOde

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology Set Metric NormedSpace
open scoped Matrix Kronecker

namespace Kondo

namespace Pulse

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E] [NormedAlgebra ℚ E]

omit [NormedAlgebra ℝ E] in
theorem cancel (D : E) : exp D * exp (-D) = 1 := by
  rw [← NormedSpace.exp_add_of_commute (Commute.refl D).neg_right,add_neg_cancel,exp_zero]

omit [NormedAlgebra ℚ E] in
theorem fixed {D P : E} (h : D*P = 0) (t : ℝ) : exp (t • D) * P = P := by
  have hd (x : ℝ) : HasDerivAt (fun s : ℝ => exp (s • D)*P) 0 x := by
    simpa only [mul_assoc,h,mul_zero] using (hasDerivAt_exp_smul_const D x).mul_const P
  have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0
  simpa only [zero_smul,exp_zero,one_mul] using he

theorem sandwich {D F B : E} (hc : D * F - F * D = B) (hb : Commute D B)
    (t : ℝ) : exp (t • D) * F * exp (t • (-D)) = F + t • B := by
  let g := fun x : ℝ => exp (x • D) * F * exp (x • (-D)) - x • B
  have hd (x : ℝ) : HasDerivAt g 0 x := by
    have h := (((hasDerivAt_exp_smul_const D x).mul_const F).mul
      (hasDerivAt_exp_smul_const' (-D) x)).sub ((hasDerivAt_id' x).smul_const B)
    have hm : exp (x • D) * B * exp (x • (-D)) = B := by
      rw [(hb.smul_left x).exp_left.eq,mul_assoc,smul_neg,cancel,mul_one]
    have hh : exp (x • D) * D * F * exp (x • (-D)) +
        exp (x • D) * F * (-D * exp (x • (-D))) = B := by
      calc
        _ = exp (x • D) * (D*F-F*D) * exp (x • (-D)) := by
          simp only [mul_add,add_mul,mul_assoc,neg_mul,mul_neg,sub_eq_add_neg]
        _ = B := by rw [hc,hm]
    simpa only [Pi.sub_apply,Pi.mul_apply,one_smul,hh,sub_self,g] using! h
  have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0
  simpa only [g,zero_smul,exp_zero,one_mul,mul_one,sub_zero,sub_eq_iff_eq_add] using he

theorem pull {D F B : E} (hc : D * F - F * D = B) (hb : Commute D B)
    (s : ℝ) : exp (s • D) * F = (F + s • B) * exp (s • D) := by
  rw [← sandwich hc hb,mul_assoc _ (exp _),smul_neg]
  have hh := cancel (-(s • D))
  rw [neg_neg] at hh
  rw [hh,mul_one]

end Pulse

end Kondo
