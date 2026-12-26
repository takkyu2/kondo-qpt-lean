module

public import Kondo.SignLimit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace SpinSign

open Choi Fold Sectors

variable {V S I : Type} [Fintype V] [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
  {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u T x : ℝ}

variable {P : Whole S I}

def onDiag (F : S → Duo I) : Whole S I :=
  Matrix.of fun i j => if i.1 = j.1 then F i.1 i.2 j.2 else 0

omit [Fintype S] [Fintype I] [DecidableEq I] in
theorem block_diag (F : S → Duo I) (s t : S) :
    blockAt (onDiag F) s t = if s=t then F s else 0 := by
  ext i j
  by_cases he : s = t <;> simp [blockAt,onDiag,he]

theorem with_drift (h : Preserves P) (A : S → Matrix I I ℝ) :
    Preserves (exp (P + onDiag (fun s => drift (A s) (A s)))) := by
  let D := onDiag (fun s => drift (A s) (A s))
  let K := onDiag (fun s => A s ⊗ₖ A s)
  apply closed (f := 𝓝[>] (0 : ℝ))
    (Y := fun x => exp (P + (D + x • K)))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    apply Preserves.shift (r := x⁻¹)
    intro s t
    simp only [block_add,block_scale,K,D,block_diag,block_id]
    by_cases hs : s = t
    · subst t
      simp only [↓reduceIte,add_assoc,enlarge hx']
      exact (h s s).add ((Choi.single (fun _ : Unit => 1+x • A s)).scale (by positivity))
    simp only [ite_eq_right hs,smul_zero,add_zero]
    exact h s t
  apply exp_continuous.continuousAt.tendsto.comp
  have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [zero_smul,add_zero] using! (tendsto_const_nhds (x := P)).add
    ((tendsto_const_nhds (x := D)).add (h0.smul (tendsto_const_nhds (x := K))))

end SpinSign

end Kondo
