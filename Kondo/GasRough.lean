module

public import Kondo.GasView

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

open Kondo.Wick

variable {X P I M : Type}

variable [Fintype X] {J : X → Dir → ℝ} {F L : X → X → ℝ}

namespace View

variable (v : View J F L) (q : Bool) (f : Obs X) (W : List (Field X))

def readBase (v : View J F L) (q : Bool) (W : List (Field X)) : Obs X →ₗ[ℝ] ℝ where
  toFun f := v.base q f W
  map_add' f g := by
    rw [base,base,base,← map_add]
    apply congrArg v.test
    ext Y
    simp [project]
  map_smul' a f := by
    rw [base,base,RingHom.id_apply,← map_smul]
    apply congrArg v.test
    ext Y
    simp [project]

omit [Fintype X] in
theorem base_skew : Skew (v.base q f) := by
  intro U V R
  have hs : Skew (project (v.r.val q) f) := (v.r.skew q f).map low
  rw [base,base,← smul_eq_mul,← map_smul]
  apply congrArg v.test
  ext Y
  rw [Pi.smul_apply,List.append_assoc (U++V),List.append_assoc (V++U),hs,smul_eq_mul]

theorem rough {s : ℝ} (hs : 0 < s) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ q (f : Obs X), (∀ b, |f b| ≤ 1) →
      ∀ W, |v.base q f W| ≤ a * s^W.length := by
  choose c hc he using fun q b => (v.base_skew q (Pi.single b 1)).finite hs
  have hb (q : Bool) : 0 ≤ ∑ b, c q b := sum_nonneg fun b _ => hc q b
  let a := ∑ q, ∑ b, c q b
  refine ⟨a,sum_nonneg (fun q _ => hb q),fun q f hf W => ?_⟩
  have eq : f = ∑ b, f b • (Pi.single b 1 : Obs X) := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  change |v.readBase q W f| ≤ _
  conv_lhs => rw [eq,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hq : ∑ b, c q b ≤ a := single_le_sum (f := fun q => ∑ b, c q b)
    (fun q _ => hb q) (mem_univ q)
  apply le_trans _ (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ s^W.length))
  rw [Finset.sum_mul]
  refine sum_le_sum fun b _ => ?_
  rw [map_smul,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf b)).trans (he q b W)

end View

end Gas

end Kondo
