module

public import Kondo.ChoiExp

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker

namespace Kondo

namespace Choi

variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I]

open NormedSpace
open scoped Matrix.Norms.Operator

def drift (A B : Matrix I I ℝ) : Duo I := A ⊗ₖ (1 : Matrix I I ℝ) + (1 : Matrix I I ℝ) ⊗ₖ B

omit [Fintype D] [Fintype I] in
theorem enlarge {x : ℝ} (hx : 0 < x) (A B : Matrix I I ℝ) :
    drift A B + x • (A ⊗ₖ B) + x⁻¹ • (1 : Duo I) =
      x⁻¹ • ((1+x • A) ⊗ₖ (1+x • B)) := by
  simp only [drift,add_kronecker,kronecker_add,smul_kronecker,kronecker_smul,
    one_kronecker_one,smul_add,inv_smul_smul₀ hx.ne']
  abel

theorem drift_exp {F : D → D → Duo I} (h : Good F) (A : D → Matrix I I ℝ) :
    Good (fun a b => exp (F a b + drift (A a) (A b))) := by
  apply good_limit (s := 𝓝[>] (0:ℝ))
    (G := fun x a b => exp (F a b + (drift (A a) (A b) + x • (A a ⊗ₖ A b))))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    apply shift (r := x⁻¹)
    have hh (a b : D) : F a b + (drift (A a) (A b) + x • (A a ⊗ₖ A b)) + x⁻¹ • 1 =
        F a b + x⁻¹ • ((1+x • A a) ⊗ₖ (1+x • A b)) := by
      rw [add_assoc,enlarge hx']
    simp only [hh]
    exact h.add ((single (fun a => 1+x • A a)).scale (by positivity))
  intro a b
  apply exp_continuous.continuousAt.tendsto.comp
  have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [zero_smul,add_zero] using!
    (tendsto_const_nhds (x := F a b)).add
      ((tendsto_const_nhds (x := drift (A a) (A b))).add
      (h0.smul
        (tendsto_const_nhds (x := A a ⊗ₖ A b))))

end Choi

end Kondo
