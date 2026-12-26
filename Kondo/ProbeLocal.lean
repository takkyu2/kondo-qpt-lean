module

public import Kondo.ShieldRim
public import Kondo.SlabOperator

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Probe

open Kondo.Flow Polymer

variable {V I : Type} [Fintype V] {A B C D S X P H' : Op V}
  {a b t d k q : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

open Growth
variable {o : V → ℕ} {J : V → V → ℝ} {η f : V → ℝ} {i j : V}
  {g u δ : ℝ} {n m : ℕ} {R U : Finset V}

open Pulse

def trunc (A : Op V) (o : V → ℕ) (a : ℝ) (n : ℕ) (i : V) :=
  ∑ k ∈ range n, a^k • Slab.term A o i k

theorem zero_of_le (h : (reach J ^ n) i j = 0) (hl : m ≤ n) :
    (reach J ^ m) i j = 0 := by
  induction n with
  | zero => simpa [Nat.eq_zero_of_le_zero hl] using h
  | succ n ih =>
    rcases hl.eq_or_lt with e|e
    · rwa [e]
    exact ih (reach_prev h (.inl rfl)) (by omega)

theorem leg_local (p : Mild o J g u a) (hn : (reach J ^ n) i j = 0)
    (hl : m ≤ n) (s : Bool) :
    Commute (atSite j locZ) (Slab.leg (H o J g u) o i s m) := by
  have he := nest_apart p.inj p.sym g u (i,s,false) j m (zero_of_le hn hl)
  apply Commute.smul_right
  show _ * _ = _ * _
  simpa [Pulse.leg] using (he false _ (even_graded z_even)).symm

theorem leg_swap {Z : Op V} (hz : Zᵀ = Z) (hx : Commute Z X) : Commute Z Xᵀ := by
  show _ * _ = _ * _
  simpa only [transpose_mul,hz] using congrArg Matrix.transpose hx.eq.symm

theorem pair_local {Z : Op V} (hz : Zᵀ = Z) (hx : Commute Z X) (hy : Commute Z A) :
    Commute Z (Slab.pair n X A) :=
  (((leg_swap hz hx).mul_right hy).smul_right _).sub_right (hx.mul_right (leg_swap hz hy))

theorem trunc_local (p : Mild o J g u a) (hj : j ∉ ball J i n) :
    Commute (atSite j locZ) (trunc (H o J g u) o a n i) := by
  have hn : (reach J ^ n) i j = 0 := by simpa [ball] using hj
  refine Commute.sum_right _ _ _ fun k hk => Commute.smul_right ?_ _
  refine Commute.sum_right _ _ _ fun r hr => Commute.smul_right ?_ _
  have hl := mem_range.mp hk
  have hr' := mem_range.mp hr
  have he (s : Bool) : Commute (atSite j locZ) (Slab.pairAt (H o J g u) o i s k r) :=
    pair_local (by simp) (leg_local p hn (by omega : r ≤ n) s)
      (leg_local p hn (by omega : k-r ≤ n) s)
  exact (he false).sub_right (he true)

end Probe

end Kondo
