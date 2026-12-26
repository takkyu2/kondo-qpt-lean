module

public import Kondo.GasInsert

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

structure Graded (ε : ℝ) (D : Module.End ℝ (List I → ℝ)) : Prop where
  sign : |ε| = 1
  skew : ∀ {G}, Skew G → Skew (D G)
  shift : ∀ {G}, Skew G → ∀ z, D (lead z G) = ε • lead z (D G)

/-- A local density with its equal-site expectation removed. -/
def densityOp (b c : I) (k : ℝ) : Module.End ℝ (List I → ℝ) :=
  prependPair (some (b,c)) - k • LinearMap.id

def triple (a b c : I) (k : ℝ) : Module.End ℝ (List I → ℝ) :=
  (densityOp b c k).comp (lead a)

theorem densityOp_at (b c : I) (k : ℝ) (G : List I → ℝ) (A : List I) :
    densityOp b c k G A = G (b::c::A) - k*G A := rfl

theorem triple_at (a b c : I) (k : ℝ) (G : List I → ℝ) (A : List I) :
    triple a b c k G A = G (a::b::c::A) - k*G (a::A) := rfl

theorem lead_graded (a : I) : Graded (-1) (lead a) := by
  refine ⟨by norm_num, fun h => h.tail [a], ?_⟩
  intro F h z
  ext A
  rw [lead_at,lead_at,Pi.smul_apply,smul_eq_mul,neg_one_mul,lead_at,lead_at]
  exact h.pair _ _ _

theorem densityOp_graded (b c : I) (k : ℝ) : Graded 1 (densityOp b c k) := by
  refine ⟨by norm_num,?_,?_⟩
  · intro F h A B R
    rw [densityOp_at,densityOp_at,h A B R]
    have he := (h.tail [b,c]) A B R
    simp only [List.cons_append,List.nil_append] at he
    rw [he]
    ring
  intro F h z
  simp [densityOp,map_sub,map_smul,lead_prependPair h]

theorem triple_graded (a b c : I) (k : ℝ) : Graded (-1) (triple a b c k) := by
  have hl := lead_graded a
  have hd := densityOp_graded b c k
  refine ⟨hl.sign,fun h => hd.skew (hl.skew h),?_⟩
  intro F h z
  simp only [triple,LinearMap.comp_apply,hl.shift h,map_smul,hd.shift (hl.skew h),one_smul]

theorem Graded.twice (h : Graded ε D) : ε*ε = 1 := by
  rw [← sq,← sq_abs,h.sign,one_pow]

def defect (C : I → I → ℝ) (ε : ℝ) (D : Module.End ℝ (List I → ℝ)) (z : I)
    (G : List I → ℝ) := ε • root C z (D G) - D (root C z G)

theorem defect_lead (h : Skew G) (a z : I) :
    defect C (-1) (lead a) z G = C z a • G := by
  ext A
  simp only [defect,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,lead_at,root_at,cut_cons]
  rw [h.pair a z]
  change -1*(-G (z::a::A) - cut C z A (lead a G)) -
    (G (z::a::A) - (C z a * G A - cut C z A (lead a G))) = _
  ring

theorem defect_densityOp (h : Skew G) (b c z : I) (k : ℝ) :
    defect C 1 (densityOp b c k) z G = C z b • lead c G - C z c • lead b G := by
  simp only [defect,densityOp,one_smul,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    map_sub,map_smul,root_prependPair h,hit]
  abel

end Gas.Hub

end Kondo
