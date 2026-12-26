module

public import Kondo.ShoalStochastic
public import Kondo.ReefRestrict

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

open Reverse Axis

def walkK (L : ℕ) (d : ℝ) :=
  step (freeK (honeyJ L) d) (Infra.count (freeK (honeyJ L) d))

theorem move (hd : Size L d) (x : Honey L) :
    ∃ p : Equiv.Perm (Honey L), ∀ y, (x.1 = y.1 ↔ true = (p y).1) ∧
      walkK L d x y = walkK L d (true,0) (p y) := by
  let r := honeySlide (!x.1,x.2)
  have he : r.site x = (true,0) := by
    cases hx : x.1 <;> simp [r,honeySlide,signedBondMotion,centerHoney,hx]
  refine ⟨r.site,fun y => ⟨?_,?_⟩⟩
  · cases hx : x.1 <;> cases hy : y.1 <;>
      simp [r,honeySlide,signedBondMotion,centerHoney,hx,hy]
  rw [← he]
  by_cases he' : x = y <;>
    simp only [walkK,step,Matrix.of_apply,links,EmbeddingLike.apply_eq_iff_eq,he',↓reduceIte,
    Mirror.cov_kernel r.site honey_symm honey_symm r.sq r.hop hd.pos]

theorem same_cap (hd : Size L d) (x y : Honey L) (h : x.1 = y.1) :
    walkK L d x y ≤ 0.01343 := by
  obtain ⟨p,hp⟩ := move hd x
  rw [(hp y).2]
  have hh := (hp y).1.mp h
  generalize p y = z at hh ⊢
  rcases z with ⟨b,i,j⟩
  change true = b at hh
  subst b
  by_cases he : (i,j)=(0,0)
  · norm_num [he,walkK,step,links,Prod.ext_iff]
  have hD := (Radial.parameters hd).2.2.2.2.2.1
  have ha : (true,0) ≠ ((true,i,j):Honey L) := fun eq => he (congrArg Prod.snd eq.symm)
  simp only [walkK,step,Matrix.of_apply,links,ha,↓reduceIte]
  rw [div_le_iff₀ (by linarith only [hD] : 0 < Infra.count (freeK (honeyJ L) d))]
  have hu := aa hd he
  unfold linkA at hu
  linarith only [hu,hD]

end Shoal

end Kondo
