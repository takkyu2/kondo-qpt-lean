module

public import Kondo.PairSums
public import Kondo.PairEndpoints

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pairing

open Plane

variable {L : ℕ} {g u a k ε : ℝ} {d : Axis}
  {I D V : Type} [Fintype I] [Fintype D] [Fintype V] {p : I → V} {q : D → V}

open Growth
variable {ω : Op (Honey L) →ₗ[ℝ] ℝ}

def raw (X : Honey L → Op (Honey L)) (ω : Op (Honey L) →ₗ[ℝ] ℝ) (i j : Site) :=
  mixed X ω (honeyMod L i) (honeyMod L j)

theorem moved_pair {o : V → ℕ} {J : V → V → ℝ}
    {ρ : Op V →ₗ[ℝ] ℝ} (p : Mild o J g 0 a)
    (hi : Insulator (H o J g 0) k 0) (hw : Ground (H o J g 0) ρ)
    (π : Motion J) (hπ : ∀ i, π.sign i = 1) (i j : V) :
    mixed (Slab.slab (H o J g 0) o a) ρ (π.site i) (π.site j) =
    mixed (Slab.slab (H o J g 0) o a) ρ i j := by
  rw [mixed,mixed,← Probe.slab_shift π p hπ,← π.on_site p.inj _ z_even,
    ← map_mul,π.ground_act p.inj hi hw]

theorem time_shift (p : Mild (ordering _) (honeyJ L) g 0 a)
    (hg : 0 < g) (hw : Ground (H (ordering _) (honeyJ L) g 0) ω) :
    Periodic (raw (Slab.slab (H (ordering _) (honeyJ L) g 0) (ordering _) a) ω) := by
  intro x i j
  let π := honeySlide (honeyMod L (false,-x))
  have hπ : ∀ i, π.sign i = 1 := fun _ => rfl
  obtain ⟨_,hi⟩ := (honey_finite L g 0 hg le_rfl).1
  rw [raw,raw,← honey_slide_mod,← honey_slide_mod]
  exact moved_pair p hi hw π hπ _ _

def grad (Z : Plane.Table) (d : Axis) (c : Bool) (y : Pt) :=
  Z false c (y+step d) - Z true c y

def weight (d : Axis) (c : Bool) (x : Pt) (s t : Finset Pt) (α β : Pt → ℝ) (Z : Plane.Table) :=
  ∑ i ∈ s, ∑ j ∈ t, α i * β j * grad Z d c (x+i-j)

theorem weight_eq (d : Axis) (c : Bool) (x : Pt) (s t : Finset Pt) (α β : Pt → ℝ)
    {X : Honey L → Op (Honey L)} (hp : Periodic (raw X ω)) :
    weight d c x s t α β (table (raw X ω)) =
      honeySign (c,0) * combine (left L d x s) (right L c t)
        (fun i => α i.val) (fun j => β j.val) (mixed X ω) := by
  unfold weight combine
  rw [← Finset.sum_attach]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_attach]
  refine sum_congr rfl fun j _ => ?_
  have ha := hp.diff false c (x+i.val+step d) j.val
  have hb := hp.diff true c (x+i.val) j.val
  rw [show x+i.val+step d-j.val = x+i.val-j.val+step d by abel] at ha
  simp only [grad,table,honeySign,Bool.false_eq_true,↓reduceIte,← ha,← hb]
  cases c <;> simp [raw,left,right,edge]
  ring

end Pairing

end Kondo
