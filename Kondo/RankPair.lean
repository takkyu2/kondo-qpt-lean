module

public import Kondo.Range

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I : Pattern V}
  {A B : Op V} {Y Z : Atom} {η : V → ℝ}


theorem image_trans {X : Op V} (hb : Bᵀ = B) (hx : Xᵀ = X) :
    (B * X * B)ᵀ = B * X * B := by
  rw [transpose_mul,transpose_mul,hb,hx,mul_assoc]

theorem PS_SS (h : i ≠ j) :
    P i * occ j * (occ i * occ j) = P i * occ j := by
  rw [← mul_assoc,mul_assoc _ (occ j),occ_comm h.symm,← mul_assoc,
    P_occ,mul_assoc,occ_sq]

theorem PP_SS (h : i ≠ j) :
    P i * P j * (occ i * occ j) = P i * P j := by
  rw [← mul_assoc,mul_assoc _ (P j),P_occ_comm h.symm,← mul_assoc,
    P_occ,mul_assoc,P_occ]

theorem TT_SS (h : i ≠ j) :
    T i * T j * (occ i * occ j) = T i * T j := by
  have ht : T j * occ i = occ i * T j := by
    rw [← partAt_one,occ_site]
    exact disjoint_sites h.symm _ _
  rw [← mul_assoc,mul_assoc _ (T j),ht,← mul_assoc,T_occ,mul_assoc,T_occ]

theorem SS_image (ho : Function.Injective o) (h : i ≠ j) {X : Op V}
    (hx : X * (occ i * occ j) = X) :
    X * bond o i j * etaProj i j = X * bond o i j := by
  rw [mul_assoc,bond_eta ho h,← bond_SS ho h,← mul_assoc,hx]

theorem trace_PS (h : i ≠ j) : trace (P i * occ j) = trace (etaProj i j) := by
  rw [occ_site,P]
  change trace (duo i j singlet (1-charge*charge)) = _
  have he : trace singlet = 1 := part_trace 0
  have hc : trace (charge * charge) = 4 := part_trace 2
  rw [duo_trace h,he,trace_sub,hc,etaProj,trace_smul,eta_cap_trace h]
  norm_num [Orb]
  ring

theorem PS_image (ho : Function.Injective o) (h : i ≠ j) :
    bond o i j * (P i * occ j) * bond o i j = etaProj i j := by
  have ht : (P i * occ j)ᵀ = P i * occ j := by
    rw [transpose_mul,occ_trans,P_trans,P_occ_comm h]
  have hs := proj_mul (P_occ_comm h) (P_sq i) (occ_sq j)
  have he := P_isometry ho h (keep_mul (P_occ_comm h) (P_sq i))
      (by rw [← mul_assoc,P_sq]) hs
  apply proj_same (image_trans (bond_trans _ _ _) ht) (eta_trans h)
    (proj_image he) (eta_sq h)
  · rw [mul_assoc _ _ (etaProj i j),mul_assoc _ (P i * occ j),
      ← mul_assoc (P i * occ j),SS_image ho h (PS_SS h),← mul_assoc]
  · rw [proj_trace hs he,trace_PS h]

theorem SP_image (ho : Function.Injective o) (h : i ≠ j) :
    bond o i j * (occ i * P j) * bond o i j = etaProj i j := by
  rw [← P_occ_comm h.symm,bond_symm,PS_image ho h.symm,eta_symm h.symm]

def backProj (o : V → ℕ) (i j : V) :=
  bond o i j * (P i * P j) * bond o i j

theorem back_trans (o : V → ℕ) (h : i ≠ j) :
    (backProj o i j)ᵀ = backProj o i j :=
  image_trans (bond_trans _ _ _) (pp_trans h)

theorem back_square (ho : Function.Injective o) (h : i ≠ j) :
    backProj o i j * backProj o i j = backProj o i j :=
  proj_image (P_isometry ho h (keep_mul (P_comm h) (P_sq i))
    (by rw [← mul_assoc,P_sq]) (pp_sq h))

theorem back_eta (ho : Function.Injective o) (h : i ≠ j) :
    backProj o i j * etaProj i j = backProj o i j := by
  rw [backProj,mul_assoc _ (P i * P j),mul_assoc,SS_image ho h (PP_SS h)]

theorem eta_back (ho : Function.Injective o) (h : i ≠ j) :
    etaProj i j * backProj o i j = backProj o i j := by
  have he := congrArg Matrix.transpose (back_eta ho h)
  rw [transpose_mul,back_trans o h,eta_trans h] at he
  exact he

theorem SS_gram (ho : Function.Injective o) (h : i ≠ j) :
    bond o i j * (occ i * occ j) * bond o i j = (4:ℝ) • etaProj i j := by
  rw [mul_assoc,bond_SS ho h,← mul_assoc,bond_pair ho h]

theorem TT_gram (ho : Function.Injective o) (h : i ≠ j) :
    bond o i j * (T i * T j) * bond o i j =
    (2:ℝ) • etaProj i j + backProj o i j := by
  have he (k : V) : T k = occ k - P k := by rw [occ_parts]; abel
  rw [he i,he j,sub_mul,mul_sub,mul_sub,mul_sub,mul_sub,mul_sub,
    sub_mul,sub_mul,sub_mul,SS_gram ho h,PS_image ho h,SP_image ho h,backProj]
  module

end Kondo
