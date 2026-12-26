module

public import Kondo.ShoalSpots
public import Kondo.ShoalCube

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Shoal

open Real DOS Readout Diffusion Trinomial

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {T B : Matrix V V ℝ}
  {e τ f η : V → ℝ} {ω : Op V →ₗ[ℝ] ℝ} {b c a h d D C L' : ℝ}
  {L n m : ℕ}

open Reverse Reef Axis

theorem center (hd : Size L d) :
    (0.1002 ≤ ∑ y, like (walkK L d) Prod.fst (true,0) y) ∧
    (0.071 ≤ ∑ y, unlike (walkK L d) Prod.fst (true,0) y ^ 2) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_prod_type (f := fun y =>
    unlike (walkK L d) Prod.fst (true,0) y ^ 2),Fintype.sum_bool]
  simp only [like,unlike,Bool.true_eq_false,↓reduceIte,sum_const_zero,add_zero,
    zero_pow (by decide : 2 ≠ 0),zero_add]
  constructor
  · refine le_trans ?_ ((show (sameSide.map fun s => ((s.1:ℝ)/10000)^1).sum ≤
        ∑ t : Point L, walkK L d (true,0) (true,t) ^ 1 from
      subtotal hd same_data.1 same_data.2 1 ?_).trans_eq (by simp))
    · norm_num [sameSide,Reef.three,six]
    intro s hs
    have ht : (true,0) ≠ ((true,site (L+3) s):Honey L) :=
      fun h => no_origin hd hs (congrArg Prod.snd h.symm)
    rw [links,ite_eq_right ht]
    exact same_min hd hs
  refine le_trans ?_ (subtotal hd across_data.1 across_data.2 2 ?_)
  · norm_num [Reef.across,Reef.three,six]
  intro s hs
  rw [links,ite_eq_right (by simp)]
  exact across_min hd hs

theorem cells (hd : Size L d) (x : Honey L) :
    (0.1002 ≤ ∑ y, like (walkK L d) Prod.fst x y) ∧
    (0.071 ≤ ∑ y, unlike (walkK L d) Prod.fst x y ^ 2) := by
  obtain ⟨p,hp⟩ := move hd x
  have hh := center hd
  rw [← Equiv.sum_comp p (like (walkK L d) Prod.fst (true,0)),
    ← Equiv.sum_comp p (fun y => unlike (walkK L d) Prod.fst (true,0) y ^ 2)] at hh
  simp only [like,unlike,(hp _).1,(hp _).2] at hh ⊢
  exact hh

theorem third_moment (hd : Size L d) {U : Honey L → Honey L → ℝ} {e : Honey L → ℝ}
    (he : Eigen (freeK (honeyJ L) d) U e) :
    ∑ k, val (e k) (Infra.count (freeK (honeyJ L) d)) ^ 3 ≤ 0.03*Fintype.card (Honey L) := by
  have hD := count_pos hd
  have hk := (Radial.parameters hd).1
  rw [cube_trace he hD (Radial.degree hd.pos)]
  exact third (row (Radial.degree hd.pos) hD) (fun i => by simp [step,links])
    (pos hk.nn hD) (flip hk.sym _) (s := Prod.fst) (same_cap hd)
    (fun i => (cells hd i).1) (fun i => (cells hd i).2)

end Shoal

end Kondo
