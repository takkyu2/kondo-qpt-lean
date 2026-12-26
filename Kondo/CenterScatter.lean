module

public import Kondo.CenterAlgebra
public import Kondo.HubClose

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
  {D : Module.End ℝ (List (Field X) → ℝ)} {ε k M l b α β : ℝ}
  {G : List (Field X) → ℝ} {C : Field X → Field X → ℝ}

def centered (o : Bool) (y : X) (t : Bool) : Module.End ℝ (List (Field X) → ℝ) :=
  triple (o,y,t) (true,y,!t) (false,y,!t) (1/2)

def bounce (u : ℝ) (J : X → Dir → ℝ) (U : Pack s → List (Field X) → ℝ)
    (h : Pack s) (o : Bool) (y : X) (t : Bool) :=
  (∑ i, (J y i * twist o (axis i) t) • lead (o,y,flip (axis i) t) (U (h.mark y i))) -
    u • centered o y t (U h)

def scatter (u : ℝ) (J : X → Dir → ℝ) (K : X → X → ℝ)
    (U : Pack s → List (Field X) → ℝ) (h : Pack s) (o : Bool) (x : X) (t : Bool) :=
  ∑ y, orientKernel K o x y • bounce u J U h o y t

def value (s : Spins π) (v : View J F L) (e : ℝ) (h : Pack s) := h.val v e

theorem val_skew (h : Pack s) (v : View J F L) (e : ℝ) :
    Skew (value s v e h) := part_skew _ _ _ _ _

theorem Law.scatter (hw : Law u v.r) (e : ℝ) (h : Pack s) (o : Bool) (x : X) (t : Bool) :
    root (kernel (F-L)) (o,x,t) (value s v e h) =
      -shade e h.tail • value s v e (h.push (o,x,t)) +
      Hub.scatter u J (F-L) (value s v e) h o x t := by
  ext A
  change remainder (kernel (F-L)) (part e v h.tag h.obs h.tail) (o,x,t) A = _
  rw [hw.part_front,add_assoc,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  simp only [Hub.scatter,bounce,centered,pass,toss,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    Pi.sub_apply,triple_at,lead_at,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [value,Pack.val,Pack.mark,cubic,List.cons_append,List.nil_append]
  ring

theorem Graded.scatter (hd : Graded ε D) (u : ℝ) (J : X → Dir → ℝ) (K : X → X → ℝ)
    (U : Pack s → List (Field X) → ℝ) (hu : ∀ h, Skew (U h))
    (h : Pack s) (o : Bool) (x : X) (t : Bool) :
    D (scatter u J K U h o x t) = ε • scatter u J K (D ∘ U) h o x t := by
  simp only [Hub.scatter,bounce,centered,map_sum,map_smul,map_sub,hd.shift (hu _),
    hd.on_triple (hu _),Function.comp_apply,Finset.smul_sum,smul_sub]
  refine sum_congr rfl fun y _ => ?_
  ext A
  simp only [Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  ring

theorem Law.split (hw : Law u v.r) (e : ℝ) (h : Pack s) (o : Bool) (x : X) (t : Bool)
    (hd : Graded ε D) :
    ε • remainder (kernel (F-L)) (D (value s v e h)) (o,x,t) =
      defect (kernel (F-L)) ε D (o,x,t) (value s v e h) +
      -shade e h.tail • (D ∘ value s v e) (h.push (o,x,t)) +
      ε • Hub.scatter u J (F-L) (D ∘ value s v e) h o x t := by
  rw [defect,hw.scatter,map_add,map_smul,hd.scatter _ _ _ _ (fun d => val_skew d _ _),
    add_assoc,Function.comp_apply,sub_add_cancel]
  rfl

end Gas.Hub

end Kondo
