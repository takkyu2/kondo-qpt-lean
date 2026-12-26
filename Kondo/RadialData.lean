module

public import Kondo.RadialWalk
public import Kondo.RadialZones

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


open Diffusion Trinomial
variable {L : ℕ} {d : ℝ}

theorem degree (hd : 0 < d) (i : Honey L) :
    Readout.degree (freeK (honeyJ L) d) i = Infra.count (freeK (honeyJ L) d) :=
  Readout.regular (honey_shell L) (DOS.kernel_symmetric honey_symm _)
    (fun m => Mirror.cov_kernel m.site honey_symm honey_symm m.sq m.hop hd) i

theorem column (hd : 0 < d) (i : Honey L) :
    Infra.count (freeK (honeyJ L) d) = kernelNorm (honeyJ L) d i - freeK (honeyJ L) d i i := by
  let K := freeK (honeyJ L) d
  have he (j : Honey L) : K j i = Readout.links K i j + if j=i then K i i else 0 := by
    by_cases h : j=i
    · simp [Readout.links,h]
    rw [ite_eq_right h,add_zero,Readout.links,ite_eq_right (Ne.symm h)]
    exact DOS.kernel_symmetric honey_symm _ _ _
  rw [← degree hd,kernelNorm]
  change Readout.degree K i = (∑ j, K j i) - K i i
  conv_rhs => lhs; rw [sum_congr rfl fun j _ => he j]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),add_sub_cancel_right]
  rfl

theorem parameters (h : Size L d) :
    let K := freeK (honeyJ L) d
    let A := value K
    let D := Infra.count K
    Regular K A ∧ 0.22384 ≤ A ∧ A ≤ 0.2243 ∧ 0.0901 ≤ A-D ∧ A-D ≤ 0.09106 ∧
      0.13278 ≤ D ∧ D ≤ 0.1342 := by
  let K := freeK (honeyJ L) d
  let i : Honey L := (false,0)
  obtain ⟨ha,hb,hc,hd,he,hf,_⟩ := honey_kernel L d h.pos h.cap h.large i
  rw [← column h.pos i] at he hf
  have hr := regulate (honey_shell L) h.pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<0.13278) he)
  have ht : kernelNorm (honeyJ L) d i = value K := by
    rw [kernelNorm]
    exact (sum_congr rfl fun j _ => hr.sym j i).trans (hr.row i)
  rw [ht] at ha hb
  rw [hr.diagonal (degree h.pos) i] at hc hd
  exact ⟨hr,ha,hb,hc,hd,he,hf⟩

theorem nn_floor (h : Size L d) (i j : Honey L) :
    0.01949*(honeyJ L i j)^2 ≤ freeK (honeyJ L) d i j := by
  by_cases ht : ∃ a, honeyStep i a=j
  · obtain ⟨a,rfl⟩ := ht
    conv_lhs => rw [honeyJ,bonds_at _ _ i (honey_inj i),one_pow,mul_one]
    rw [(parameters h).1.sym i]
    exact ((honey_kernel L d h.pos h.cap h.large i).2.2.2.2.2.2 a).1
  push Not at ht
  have hz : honeyJ L i j = 0 := by simp [honeyJ,bonds,ht]
  rw [hz]
  norm_num
  exact (parameters h).1.nn _ _

end Radial

end Kondo
