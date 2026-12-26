module

public import Kondo.WickCut
public import Kondo.Comm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I V : Type} [Fintype V] {C : I → I → ℝ} {x : I}
  {F : I → Op V} {X : Op V}

def product (F : I → Op V) (w : List I) := (w.map F).prod

@[simp] theorem product_nil (F : I → Op V) : product F [] = 1 := rfl

theorem product_cons (F : I → Op V) (x : I) (w : List I) :
    product F (x::w) = F x * product F w := rfl

theorem pass_through {w : List I} (h : ∀ y ∈ w, anti X (F y) = C x y • 1) :
    X * product F w = cut C x w (product F) +
      (-1:ℝ)^w.length • (product F w * X) := by
  induction w with
  | nil => simp
  | cons y w ih =>
    have he := h y List.mem_cons_self
    rw [anti] at he
    have hr := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hl : cut C x w (fun A => product F (y::A)) =
        F y * cut C x w (product F) :=
      (map_cut (LinearMap.mulLeft ℝ (F y)) C x w (product F)).symm
    rw [product_cons,← mul_assoc,eq_sub_of_add_eq he,sub_mul,smul_mul_assoc,one_mul,
      mul_assoc (F y) X (product F w),hr,cut_cons,hl,List.length_cons,pow_succ,mul_neg_one]
    simp only [mul_add,mul_smul_comm,mul_assoc,neg_smul]
    abel

theorem read_word {ω : Op V →ₗ[ℝ] ℝ} {Y : Op V}
    (he : ∀ Z, ω (F x * Z) = ω (anti X Z)) (w : List I)
    (h : ∀ y ∈ w, anti X (F y) = C x y • 1) (hw : (-1:ℝ)^w.length = -1)
    (hy : X * Y = Y * X) :
    ω (product F (x::w) * Y) = cut C x w (fun u => ω (product F u * Y)) := by
  rw [product_cons,mul_assoc,he,anti,← mul_assoc,pass_through h,hw,neg_one_smul,
    add_mul,neg_mul,mul_assoc _ X,hy,← mul_assoc (product F w) Y X,add_assoc,neg_add_cancel,add_zero]
  exact (map_cut (ω.comp (LinearMap.mulRight ℝ Y)) C x w (product F))

end Wick

end Kondo
