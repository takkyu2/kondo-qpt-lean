module

public import Kondo.GasTrain
public import Kondo.WickCouple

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

abbrev Read (X : Type) := (List (Field X) → ℝ) →ₗ[ℝ] ℝ

/-- Apply the same linear test to every suffix. -/
structure View (J : X → Dir → ℝ) (F L : X → X → ℝ) where
  r : BaseResponse J F L
  test : Read X

namespace View

variable (v : View J F L) (q o : Bool) (x y : X) (t : Bool) (p : Tag)
  (f : Obs X) (W : List (Field X))

def base (v : View J F L) (q : Bool) (f : Obs X) (W : List (Field X)) :=
  v.test fun Y => project (v.r.val q) f (W++Y)

def single (v : View J F L) (q o : Bool) (x : X) (t : Bool) (f : Obs X) (W : List (Field X)) :=
  v.test fun Y => v.r.val q f (whole (o,x,t)::(W++Y).map low)

def pair (v : View J F L) (q : Bool) (x y : X) (p : Tag) (f : Obs X) (W : List (Field X)) :=
  v.test fun Y => doubleWord (v.r.val q) x y p f (W++Y)

def source (v : View J F L) (K : X → X → ℝ) (q o : Bool) (x : X)
    (t : Bool) (f : Obs X) (W : List (Field X)) :=
  ∑ y, orientKernel K o x y * ∑ a, J y a * twist o (axis a) t *
    v.single q o y (flip (axis a) t) (addAt y (some a) f) W

theorem source_eq (K : X → X → ℝ) :
    v.test (fun Y => relay J K (v.r.val q) o x t f ((W++Y).map low)) =
      v.source K q o x t f W := by
  have e : (fun Y => relay J K (v.r.val q) o x t f ((W++Y).map low)) =
      ∑ y, orientKernel K o x y • ∑ a, (J y a * twist o (axis a) t) •
      (fun Y => v.r.val q (addAt y (some a) f) (whole (o,y,flip (axis a) t)::(W++Y).map low)) := by
    ext Y
    simp only [relay,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [e]
  simp only [source,single,map_sum,map_smul,smul_eq_mul]

theorem single_eq (hk : v.r.Exact) :
    v.single q o x t f W =
      v.base q f ((o,x,t)::W) + v.source (F-L) q o x t f W := by
  rw [single,base,← source_eq,← map_add]
  exact congrArg v.test (funext fun Y => (hk q).single o x t f (W++Y))

theorem external (hk : v.r.Exact) :
    v.test (Wick.remainder (kernel L) (project (v.r.val q) f) (o,x,t)) =
      v.source L q o x t f [] := by
  rw [← source_eq]
  exact congrArg v.test (funext fun Y => (hk q).external o x t f Y)

end View

end Gas

end Kondo
