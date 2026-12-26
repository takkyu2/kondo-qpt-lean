module

public import Kondo.SignRatio
public import Kondo.SpinVal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace OrderingField

open Thermo Readout

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m : ℕ}

open Choi Fold Sectors SpinSign

def source (f : V → ℝ) (s : Bits V) := ∑ i, f i * zval (s i)

theorem inserted (hp : ∀ i, η i * η i = 1) (o : V → ℕ) (f : V → ℝ) (h : ℝ)
    (A : Bits V → Mat V) :
    onDiag (fun s => drift (A s) (A s)) - h • iso (Sectors.relabel o hp) (M f) =
      onDiag (fun s => drift (A s - (h*source f s/2) • 1)
        (A s - (h*source f s/2) • 1)) := by
  have hh : iso (Sectors.relabel o hp) (M f) =
      onDiag (fun s => drift ((source f s/2) • 1) ((source f s/2) • 1)) := by
    apply iso_eq
    intro v
    funext ⟨s,a,b⟩
    change wave o η (M f *ᵥ v) s a b =
      (_ *ᵥ unpackM (wave o η v)) (s,a,b)
    rw [drift_wave _ _ s (a,b),diag_M,wave_entry,mulVec_diagonal]
    simp only [value,spinVal,unpack,basis_spin,source,transpose_smul,transpose_one,
      smul_mul_assoc,mul_smul_comm,one_mul,mul_one,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,wave_entry,unpack]
    ring
  rw [hh,SpinSign.diag_smul]
  ext ⟨s,⟨x,x'⟩⟩ ⟨t,⟨y,y'⟩⟩
  by_cases he : s=t
  · subst t
    simp only [onDiag,of_apply,↓reduceIte,Matrix.sub_apply,drift,kronecker_apply,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,smul_smul]
    ring
  simp [onDiag,he]

theorem insert_heat (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (f : V → ℝ) (h : ℝ) :
    Preserves (iso (Sectors.relabel o hp.1) (heat (H o J g u - h • M f) T)) := by
  rw [heat,iso_exp,map_smul,map_sub,map_smul,iso_H ho hj hp,sub_right_comm,
    inserted,smul_sub,SpinSign.diag_smul,neg_div,neg_smul (1/T) (interaction o g u),
    sub_neg_eq_add,add_comm]
  exact with_drift ((interaction_pos o hg hu).scale (by positivity)) _

theorem insert_ratio (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (f : V → ℝ) (h : ℝ) :
    let A := H o J g u - h • M f
    partitionQ A T false ≤ (Fintype.card V + 1 : ℝ) * partitionQ A T true := by
  have hr := SpinSign.ratio (insert_heat ho hj hp hg hu ht f h)
  rw [← canonical o hp.1,← map_mul,iso_trace,iso_trace] at hr
  simpa only [partitionQ,selectQ,Bool.false_eq_true,↓reduceIte,mul_one] using hr

end OrderingField

end Kondo
