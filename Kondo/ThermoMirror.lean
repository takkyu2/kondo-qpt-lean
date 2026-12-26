module

public import Kondo.ThermoSpin
public import Kondo.ThermoFree
public import Kondo.CubeReflect

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Thermo

open Choi Mirror

variable {V W D I : Type} [Fintype V] [Fintype W] [Fintype D] [Fintype I] [DecidableEq I]
  {l r : W → V} (h : Function.Bijective (Sum.elim l r))
  {J K : V → V → ℝ} {η f a b : V → ℝ} {σ : W → ℝ} {Z : Atom}
  {A B X Y : Op V} {c d t T : ℝ}

include h in
theorem double (hk : RefKernel l r K) (he : ∀ i, η (r i) = -η (l i))
    (ht : 0 < T) (hf : duplicate l r f a b) :
    free (bentSpin K η a) T + free (bentSpin K η b) T ≤ 2*free (bentSpin K η f) T := by
  have hi := (good_bent h hk he ht f).trace_sq false true
  obtain ⟨ha,hb⟩ := join_both h hf
  rw [iso_trace,iso_trace,iso_trace,join_id,ha,hb] at hi
  exact reflect_free (bentSpin_trans _ _ _) (bentSpin_trans _ _ _) (bentSpin_trans _ _ _) ht hi

theorem all_cuts (hd : 0 < d) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (ht : 0 < T) : Reflects J η (fun f => free (bentSpin (freeK J d) η f) T) := by
  intro W l r σ hw f a b hc
  let _ := Fintype.ofInjective l hw.injL
  exact double hw.sides (Mirror.reflect hw.sides hd hj hp hw.sign hw.inside hw.match' hw.cut)
    hw.color ht hc

theorem dominated [Nonempty V] (hd : 0 < d) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hn : ∀ i j, Relation.ReflTransGen (fun x y => J x y ≠ 0) i j)
    (hall : ∀ i j, J i j ≠ 0 → CanCut J η i j) (ht : 0 < T) (f : V → ℝ) :
    free (rkky (freeK J d) η) T ≤ free (bentSpin (freeK J d) η f) T := by
  obtain ⟨z,_,he,hz⟩ := minimize hj (all_cuts hd hj hp ht) f
  obtain ⟨x⟩ := ‹Nonempty V›
  have hu (y : V) : z y = z x := by
    induction hn x y with
    | refl => rfl
    | @tail a b _ hed ih => exact (hz a b hed (hall _ _ hed)).symm.trans ih
  rwa [show z = fun _ => z x from funext hu,bentSpin_const] at he

theorem cube (m : ℕ) (hd : 0 < d) (ht : 0 < T) (f : Cube m → ℝ) :
    let K := freeK (cubeJ m) d
    free (rkky K cubeColor) T ≤ free (bentSpin K cubeColor f) T :=
  dominated hd cube_symm (cube_bip m) cube_connected Mirror.cube_cuts ht f

end Thermo

end Kondo
