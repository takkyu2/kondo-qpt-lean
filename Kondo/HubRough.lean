module

public import Kondo.HubParity

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L K : X → X → ℝ} {u r e m a T : ℝ} {s : Spins π} {S : Finset V}
  {f : Obs X} {W A : List (Field X)} {v : View J F L} {c : Rates X V}
  {q o t : Bool} {x y : X} {B : Series X}

def wide (v : View J F L) (q : Bool) (f : Obs X) (A : List (Mix X)) :=
  v.test fun Y => v.r.val q f (A ++ Y.map low)

def wideMap (v : View J F L) (q : Bool) (A : List (Mix X)) : Obs X →ₗ[ℝ] ℝ where
  toFun f := wide v q f A
  map_add' f g := by
    rw [wide,wide,wide,← map_add]
    apply congrArg v.test
    ext Y
    simp
  map_smul' a f := by
    rw [wide,wide,RingHom.id_apply,← map_smul]
    apply congrArg v.test
    ext Y
    simp

omit [Fintype X] in
theorem wide_skew (v : View J F L) (q : Bool) (f : Obs X) : Skew (wide v q f) := by
  intro U A R
  rw [wide,wide,← smul_eq_mul,← map_smul]
  apply congrArg v.test
  ext Y
  rw [Pi.smul_apply,List.append_assoc (U++A),List.append_assoc (A++U),
    v.r.skew q f U A _,smul_eq_mul]

theorem test_rough (v : View J F L) {s : ℝ} (hs : 0 < s) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ q (f : Obs X), (∀ b, |f b| ≤ 1) →
      ∀ W, |wide v q f W| ≤ a * s^W.length := by
  choose c hc he using fun q b => (wide_skew v q (Pi.single b 1)).finite hs
  have hb (q : Bool) : 0 ≤ ∑ b, c q b := sum_nonneg fun b _ => hc q b
  let a := ∑ q, ∑ b, c q b
  refine ⟨a,sum_nonneg (fun q _ => hb q),fun q f hf W => ?_⟩
  have eq : f = ∑ b, f b • (Pi.single b 1 : Obs X) := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  change |wideMap v q W f| ≤ _
  conv_lhs => rw [eq,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hq : ∑ b, c q b ≤ a := single_le_sum (f := fun q => ∑ b, c q b)
    (fun q _ => hb q) (mem_univ q)
  apply le_trans _ (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ s^W.length))
  rw [Finset.sum_mul]
  refine sum_le_sum fun b _ => ?_
  rw [map_smul,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf b)).trans (he q b W)

omit [Fintype X] in
theorem part_wide (e : ℝ) (v : View J F L) (q : Bool) (f : Obs X) (W A : List (Field X)) :
    |part e v q f W A| ≤ |wide v q f (A.map whole ++ W.map low)| := by
  unfold part
  split
  · simp [read,wide]
  rw [abs_zero]
  exact abs_nonneg _

end Gas.Hub

end Kondo
