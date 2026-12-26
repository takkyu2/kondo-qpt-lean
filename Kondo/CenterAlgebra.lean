module

public import Kondo.CenterInsert
public import Kondo.MeterClose

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {I : Type} {C : I → I → ℝ} {D : Module.End ℝ (List I → ℝ)}
  {G : List I → ℝ} {ε k : ℝ}

theorem defect_triple (h : Skew G) (a b c z : I) (k : ℝ) :
    defect C (-1) (triple a b c k) z G = C z a • densityOp b c k G -
      (C z b • densityOp a c 0 G - C z c • densityOp a b 0 G) := by
  have he : defect C (-1) (triple a b c k) z G =
      densityOp b c k (defect C (-1) (lead a) z G) -
      defect C 1 (densityOp b c k) z (lead a G) := by
    simp only [triple,LinearMap.comp_apply,defect,one_smul,map_sub,map_neg,neg_one_smul]
    abel
  rw [he,defect_lead h,defect_densityOp ((lead_graded a).skew h),map_smul]
  ext A
  simp [Pi.smul_apply,lead_at,densityOp_at]

theorem Graded.on_triple (h : Graded ε D) (hs : Skew G) (a b c : I) (k : ℝ) :
    D (triple a b c k G) = ε • triple a b c k (D G) := by
  have h₁ := (lead_graded a).skew hs
  have h₂ := (lead_graded b).skew h₁
  have he (F : List I → ℝ) : triple a b c k F =
      lead c (lead b (lead a F)) - k • lead a F := rfl
  rw [he,he,map_sub,map_smul,h.shift h₂,h.shift h₁,h.shift hs,map_smul,map_smul,
    smul_smul ε ε,h.twice,one_smul,smul_sub,smul_comm k,map_smul]

theorem densityOp_test {a : ℝ} (h : Noise.Test C 4 8 a G) (ha : 0 ≤ a)
    (b c : I) (hk : |k| ≤ 1) : Noise.Test C 4 8 (145*a) (densityOp b c k G) := by
  have H := ((h.head b).head c).add (h.smul (-k))
  rw [abs_neg] at H
  have he : densityOp b c k G = _ := show densityOp b c k G =
    (fun A => G (b::c::A)) + (-k) • G by
      ext A
      simp [densityOp_at,sub_eq_add_neg]
  rw [he]
  exact H.mono (by norm_num) (by norm_num) (by
    linarith only [mul_le_mul_of_nonneg_right hk ha])

theorem triple_test {a : ℝ} (h : Noise.Test C 4 8 a G) (ha : 0 ≤ a)
    (x b c : I) (hk : |k| ≤ 1) : Noise.Test C 4 8 (1740*a) (triple x b c k G) := by
  have h₁ : Noise.Test C 4 8 (a*(4+8)) (lead x G) := h.head x
  exact (densityOp_test h₁ (by positivity) b c hk).mono (by norm_num) (by norm_num)
    (by linarith)

end Gas.Hub

end Kondo
