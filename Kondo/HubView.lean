module

public import Kondo.HubLaw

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

/-- Full fields followed by low fields. The same linear test is used on all suffixes. -/
def read (v : View J F L) (q : Bool) (f : Obs X) (W A : List (Field X)) :=
  v.test fun Y => v.r.val q f (A.map whole ++ (W++Y).map low)

def toss (u : ℝ) (K : X → X → ℝ) (o : Bool) (x : X) (t : Bool)
    (G : List (Field X) → ℝ) (A : List (Field X)) :=
  ∑ y, orientKernel K o x y * u * (G ((o,y,t)::A) / 2 - G (cubic o y t ++ A))

def pass (J : X → Dir → ℝ) (K : X → X → ℝ) (o : Bool) (x : X) (t : Bool)
    (G : Obs X → List (Field X) → ℝ) (f : Obs X) (A : List (Field X)) :=
  ∑ y, orientKernel K o x y * ∑ i, J y i * twist o (axis i) t *
    G (addAt y (some i) f) ((o,y,flip (axis i) t)::A)

theorem read_toss (u : ℝ) (K : X → X → ℝ) (o : Bool) (x : X) (t : Bool)
    (v : View J F L) (q : Bool) (f : Obs X) (W A : List (Field X)) :
    v.test (fun Y => extra u K (v.r.val q) o x t f (A.map whole ++ (W++Y).map low)) =
      toss u K o x t (read v q f W) A := by
  let G := fun U : List (Field X) => fun Y => v.r.val q f (U.map whole ++ (W++Y).map low)
  have he : (fun Y => extra u K (v.r.val q) o x t f (A.map whole ++ (W++Y).map low)) =
      ∑ y, (orientKernel K o x y * u) •
        ((2:ℝ)⁻¹ • G ((o,y,t)::A) - G (cubic o y t ++ A)) := by
    ext Y
    simp only [G,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,extra,
      List.map_cons,List.cons_append,List.map_append,List.append_assoc,div_eq_inv_mul]
  rw [he]
  simp only [toss,read,G,map_sum,map_smul,map_sub,smul_eq_mul,div_eq_inv_mul]

theorem read_pass (K : X → X → ℝ) (o : Bool) (x : X) (t : Bool)
    (v : View J F L) (q : Bool) (f : Obs X) (W A : List (Field X)) :
    v.test (fun Y => relay J K (v.r.val q) o x t f (A.map whole ++ (W++Y).map low)) =
      pass J K o x t (fun g => read v q g W) f A := by
  have he : (fun Y => relay J K (v.r.val q) o x t f (A.map whole ++ (W++Y).map low)) =
      ∑ y, orientKernel K o x y • ∑ i, (J y i * twist o (axis i) t) •
        (fun Y => v.r.val q (addAt y (some i) f)
          (whole (o,y,flip (axis i) t)::(A.map whole ++ (W++Y).map low))) := by
    ext Y
    simp only [relay,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  simp only [pass,read,map_sum,map_smul,smul_eq_mul,List.map_cons,List.cons_append]

omit [Fintype X] in
theorem read_skew (v : View J F L) (q : Bool) (f : Obs X) (W : List (Field X)) :
    Skew (read v q f W) := by
  intro U A R
  rw [read,read,← smul_eq_mul,← map_smul]
  apply congrArg v.test
  ext Y
  simp only [Pi.smul_apply,smul_eq_mul,List.map_append,List.append_assoc]
  simpa only [List.length_map,List.append_assoc,List.map_append] using
    v.r.skew q f (U.map whole) (A.map whole) (R.map whole ++ (W++Y).map low)

theorem Law.front (h : Law u v.r) (o : Bool) (x : X) (t : Bool) (q : Bool)
    (f : Obs X) (W A : List (Field X)) :
    remainder (kernel (F-L)) (read v q f W) (o,x,t) A =
      (-1:ℝ)^A.length * read v q f ((o,x,t)::W) A +
        pass J (F-L) o x t (fun g => read v q g W) f A +
        toss u (F-L) o x t (read v q f W) A := by
  let G := fun U : List (Field X) => fun Y => v.r.val q f (U.map whole ++ (W++Y).map low)
  rw [← read_toss,← read_pass,remainder,show read v q f W = fun U => v.test (G U) from rfl,
    ← map_cut,← map_sub,read,← smul_eq_mul,← map_smul,← map_add,← map_add]
  apply congrArg v.test
  ext Y
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hc := map_cut (LinearMap.proj Y) (kernel (F-L)) (o,x,t) A G
  change cut _ _ _ G Y = cut _ _ _ (fun U => G U Y) at hc
  rw [hc]
  exact (h q).front o x t f A (W++Y)

theorem Law.external (h : Law u v.r) (o : Bool) (x : X) (t : Bool) (q : Bool)
    (f : Obs X) :
    v.test (remainder (kernel L) (project (v.r.val q) f) (o,x,t)) =
      v.source L q o x t f [] + toss u L o x t (read v q f []) [] := by
  rw [← read_toss,← View.source_eq,← map_add]
  exact congrArg v.test (funext fun Y => (h q).external o x t f Y)

end Gas.Hub

end Kondo
