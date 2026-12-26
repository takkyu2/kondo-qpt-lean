module

public import Kondo.MeterTest

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick

variable {I J D V : Type} {C : I → I → ℝ} {G H : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r s b m t : ℝ}
 {w v : List I → ℝ}

theorem Meter.head (h : Meter C b r w G) (x : I) :
    Meter C b r (fun A => w (x::A)*(b+r)) (fun u => G (x::u)) := by
  intro J p a K hk W
  let q (i : Option J) := i.elim x p
  let d (i : Option J) := i.elim (1:ℝ) a
  let F (i j : Option J) : ℝ := i.elim 0 (fun k => j.elim 0 (K k))
  have hv : Realized C q d F := by
    obtain ⟨ha,V,hV,u,he,hk⟩ := hk
    refine ⟨?_,V,hV,fun i => i.elim 0 u,?_,?_⟩
    · rintro (_|i)
      · exact zero_le_one
      exact ha i
    · rintro (_|i)
      · simp [d]
      exact he i
    rintro (_|i) (_|j) <;> simp [q,F,hk]
  have hh := h hv (none::W.map some)
  rw [mix_cons,no_cut _ (fun _ _ => rfl),add_zero,
    mix_map some q d F W _ (p := p) (a := a) (K := K)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)] at hh
  simpa only [price,weight,List.map_cons,List.map_map,List.prod_cons,d,Option.elim_none,
    q,one_mul,mul_one,Function.comp_def,Option.elim_some,mul_assoc] using hh

theorem Meter.prefix (h : Meter C b r w G) (A : List I) :
    Meter C b r (fun B => w (A++B)*(b+r)^A.length) (fun u => G (A++u)) := by
  induction A generalizing w G with
  | nil => simpa
  | cons x A ih =>
    simp only [List.length_cons,List.cons_append,pow_succ',← mul_assoc]
    exact ih (h.head x)

theorem Meter.add (h : Meter C b r w G) (k : Meter C b r v H) :
    Meter C b r (fun A => w A+v A) (G+H) := by
  intro J p a K hk W
  rw [← read_apply,map_add,read_apply,read_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h hk W) (k hk W))

theorem Meter.smul (d : ℝ) (h : Meter C b r w G) :
    Meter C b r (fun A => |d| * w A) (d • G) := by
  intro J p a K hk W
  rw [← read_apply,map_smul,read_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h hk W) (abs_nonneg _)

theorem Meter.sub (h : Meter C b r w G) (k : Meter C b r v H) :
    Meter C b r (fun A => w A+v A) (G-H) := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul,← sub_eq_add_neg] using h.add (k.smul (-1))

theorem Test.meter (h : Test C b r m G) : Meter C b r (fun _ => m) G := h

theorem meter_sum {F : D → List I → ℝ} {z : D → List I → ℝ} (S : Finset D)
    (h : ∀ i ∈ S, Meter C b r (z i) (F i)) :
    Meter C b r (fun A => ∑ i ∈ S, z i A) (∑ i ∈ S, F i) := by
  intro J p a K hk W
  rw [← read_apply,map_sum,Finset.sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h i hi hk W)

end Noise

end Kondo
