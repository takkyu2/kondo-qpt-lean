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

variable (v : View J F L) (q o : Bool) (x y : X) (t : Bool) (p : Tag)
  (f : Obs X) (W : List (Field X))

theorem pair_eq (hk : v.r.Exact) :
    v.pair q x y p f W =
      -(∑ s, sg p s * v.single q true y (flip p s) f ((false,x,s)::W)) +
      (if p = 0 then 2 else 0) * (F-L) x y * v.base q f W +
      ∑ z, (F-L) x z * ∑ a, J z a * cross p (axis a) *
        v.pair q z y (p+axis a) (addAt z (some a) f) W := by
  have e : (fun Y => doubleWord (v.r.val q) x y p f (W++Y)) =
      -(∑ s, sg p s • (fun Y => v.r.val q f
        (whole (true,y,flip p s)::low (false,x,s)::(W++Y).map low))) +
      ((if p = 0 then 2 else 0) * (F-L) x y) • (fun Y => project (v.r.val q) f (W++Y)) +
      ∑ z, (F-L) x z • ∑ a, (J z a * cross p (axis a)) •
        (fun Y => doubleWord (v.r.val q) z y (p+axis a) (addAt z (some a) f) (W++Y)) := by
    ext Y
    simp only [Pi.add_apply,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact (hk q).train x y p f (W++Y)
  rw [pair,e]
  simp only [pair,single,base,map_sum,map_add,map_neg,map_smul,smul_eq_mul,
    List.cons_append,List.map_cons]

omit [Fintype X] in
theorem used_eq :
    v.base q (used x f) W =
      v.r.field q x * v.base true (addAt x none f) W -
      ∑ a, J x a * v.pair q x x (axis a) (addAt x (some a) f) W := by
  have e : (fun Y => project (v.r.val q) (used x f) (W++Y)) =
      v.r.field q x • (fun Y => project (v.r.val true) (addAt x none f) (W++Y)) -
      ∑ a, J x a • (fun Y =>
        doubleWord (v.r.val q) x x (axis a) (addAt x (some a) f) (W++Y)) := by
    ext Y
    simp only [Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    exact v.r.occupied q x f (W++Y)
  rw [base,e]
  simp only [pair,base,map_sum,map_sub,map_smul,smul_eq_mul]

end View

end Gas

end Kondo
