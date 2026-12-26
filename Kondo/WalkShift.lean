module

public import Kondo.WalkKernel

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

abbrev Point (L : ℕ) := ZMod (L+3) × ZMod (L+3)

def shiftBy (x : Point L) (i : Honey L) : Honey L := (i.1,i.2+x)

def Invariant (M : Matrix (Honey L) (Honey L) ℝ) :=
  ∀ x i j, M (shiftBy x i) (shiftBy x j) = M i j

theorem translate_free (hg : 0 < g) :
    Invariant (normal (freeK (honeyJ L) g) c) := by
  intro x i j
  let p := honeySlide (false,-x)
  have he (i) : shiftBy x i = p.site i := by
    simp [p,honeySlide,signedBondMotion,centerHoney,shiftBy,Prod.ext_iff]
  rw [he,he]
  simp only [normal,Matrix.smul_apply,Matrix.of_apply,
    Mirror.cov_kernel p.site honey_symm honey_symm p.sq p.hop hg]

def offset (L : ℕ) (a : Axis) : Point L :=
  (if a=1 then 1 else 0,if a=2 then 1 else 0)

theorem twice (i : Honey L) (a b : Axis) :
    honeyStep (honeyStep i a) b =
      shiftBy (if i.1 then offset L a-offset L b else offset L b-offset L a) i := by
  obtain ⟨s,x,y⟩ := i
  cases s <;> simp [honeyStep,shiftBy,offset,Prod.ext_iff,sub_eq_add_neg] <;>
    constructor <;> split_ifs <;> abel

theorem Invariant.exchange {M : Matrix (Honey L) (Honey L) ℝ} (h : Invariant M)
    (i j : Honey L) (x : Point L) : M (shiftBy x i) j = M i (shiftBy (-x) j) := by
  have he := h x i (shiftBy (-x) j)
  rwa [show shiftBy x (shiftBy (-x) j) = j by simp [shiftBy]] at he

end Diffusion

end Kondo
