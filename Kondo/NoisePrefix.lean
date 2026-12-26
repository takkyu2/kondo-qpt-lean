module

public import Kondo.NoiseLinear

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

theorem Test.head (h : Test C b r m G) (x : I) : Test C b r (m*(b+r)) (fun u => G (x::u)) := by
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

theorem Test.prefix (h : Test C b r m G) (A : List I) :
    Test C b r (m*(b+r)^A.length) (fun u => G (A++u)) := by
  induction A generalizing G m with
  | nil => rw [List.length_nil,pow_zero,mul_one]; exact h
  | cons x A ih =>
    rw [List.length_cons,pow_succ',← mul_assoc]
    exact ih (h.head x)

end Noise

end Kondo
