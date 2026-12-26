module

public import Kondo.WalkCurve
public import Kondo.HoneyTransfer

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Diffusion

open Real Trinomial

variable {V : Type} [Fintype V] [DecidableEq V] {J K : V → V → ℝ} {η f v w : V → ℝ}
  {T B P X Y : Matrix V V ℝ} {o : V → ℕ} {ω : Op V →ₗ[ℝ] ℝ}
  {a g C D ε k e r s t c : ℝ} {n m L : ℕ} {i j : V}

open Plane

def origin : Site := (false,0)

theorem cast_origin (L : ℕ) : honeyMod L origin = honeyOrigin L := by
  simp [origin,honeyMod,honeyOrigin]

def hop (i : Site) (a : Axis) : Site :=
  (!i.1, i.2.1 + (if a=1 then (if i.1 then 1 else -1) else 0),
    i.2.2 + (if a=2 then (if i.1 then 1 else -1) else 0))

theorem hop_mod (L : ℕ) (i : Site) (a : Axis) :
    honeyMod L (hop i a) = honeyStep (honeyMod L i) a := by
  obtain ⟨s,x,y⟩ := i
  fin_cases a <;> cases s <;> norm_num [hop,honeyStep,honeyMod]

theorem footprint (n : ℕ) :
    ∃ U : Finset Site, ∀ L, ∀ i : Honey L, (walk L^n) (honeyOrigin L) i ≠ 0 →
      ∃ j ∈ U, honeyMod L j = i := by
  induction n with
  | zero =>
    refine ⟨{origin},fun L i hi => ⟨origin,mem_singleton_self _,?_⟩⟩
    rw [cast_origin]
    by_contra hn
    simp [hn] at hi
  | succ n ih =>
    obtain ⟨U,hu⟩ := ih
    refine ⟨(U ×ˢ univ).image (fun p : Site × Axis => hop p.1 p.2),fun L i hi => ?_⟩
    rw [pow_succ,Matrix.mul_apply] at hi
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hi
    obtain ⟨x,hx,hj'⟩ := hu L j (left_ne_zero_of_mul hj)
    have he : honeyJ L j i ≠ 0 := by
      intro h
      exact right_ne_zero_of_mul hj (by simp [walk,h])
    obtain ⟨a,ha⟩ := (honey_shell L).cover j i he
    exact ⟨hop x a,mem_image.mpr ⟨(x,a),mem_product.mpr ⟨hx,mem_univ _⟩,rfl⟩,by
      rw [hop_mod,hj',ha]⟩

end Diffusion

end Kondo
