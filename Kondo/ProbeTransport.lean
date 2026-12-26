module

public import Kondo.ProbeTail
public import Kondo.Pointwise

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

variable (π : Motion J)

theorem carry_nest (p : Mild o J g u a) (X : Op V) (n : ℕ) :
    π.act o (Slab.nest (H o J g u) n X) =
      Slab.nest (H o J g u) n (π.act o X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Slab.nest_outer,Slab.nest_outer,comm,map_sub,map_mul,map_mul,π.on_H p.inj,ih]
    rfl

theorem leg_shift (p : Mild o J g u a) (hπ : ∀ i, π.sign i = 1) (i : V) (s : Bool) (n : ℕ) :
    π.act o (Slab.leg (H o J g u) o i s n) =
      Slab.leg (H o J g u) o (π.site i) s n := by
  simp only [Slab.leg,map_smul,carry_nest π p,π.on_car p.inj,hπ,one_smul]

theorem term_shift (p : Mild o J g u a) (hπ : ∀ i, π.sign i = 1) (i : V) (n : ℕ) :
    π.act o (Slab.term (H o J g u) o i n) =
      Slab.term (H o J g u) o (π.site i) n := by
  simp only [Slab.term,Slab.piece,Slab.pairAt,Slab.pair,map_sum,map_smul,map_sub,
    map_mul,π.transpose,leg_shift π p hπ]

theorem slab_shift (p : Mild o J g u a) (hπ : ∀ i, π.sign i = 1) (i : V) :
    π.act o (Slab.slab (H o J g u) o a i) =
      Slab.slab (H o J g u) o a (π.site i) := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u p.sym)
  have hu : a*8 < 1 := by linarith [p.small]
  simp only [Slab.slab_eq L (cap_leg p) p.inj p.pos.le hu]
  have ht := (Slab.inserted (cap_leg p) p.inj p.pos.le hu i).map
    (π.act o).toLinearMap.toAddMonoidHom (π.act o).toLinearMap.continuous_of_finiteDimensional
  change HasSum (fun n : ℕ => π.act o (a^n • Slab.term (H o J g u) o i n))
    (π.act o (Slab.insertion (H o J g u) o a i)) at ht
  simp only [map_smul,term_shift π p hπ] at ht
  exact ht.unique (Slab.inserted (cap_leg p) p.inj p.pos.le hu _)

end Probe

end Kondo
