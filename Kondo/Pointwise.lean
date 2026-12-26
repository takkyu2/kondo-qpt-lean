module

public import Kondo.Sharp
public import Kondo.Lattice

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ}
  {J : V → V → ℝ} {g u d : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

namespace Motion

variable (f : Motion J)

theorem on_total (ho : Function.Injective o) {A : Atom} (ha : EvenLocal A) :
    f.act o (total V A) = total V A := by
  simp only [total,map_sum,f.on_site ho _ ha]
  exact Equiv.sum_comp f.site (fun i => atSite i A)

theorem on_H (ho : Function.Injective o) (g u : ℝ) :
    f.act o (H o J g u) = H o J g u := by
  rw [H,map_add,f.kinetic_fix ho]
  congr 1
  have he (i : V) :
      f.act o (atSite i (g • exchange + (u/2) • (charge*charge))) =
      atSite (f.site i) (g • exchange + (u/2) • (charge*charge)) := by
    simp only [exchange_split,lift_add,lift_smul,lift_sub,lift_one,map_add,map_sub,
      map_smul,map_one,f.on_site ho _ evenQ,f.on_site ho _ evenP]
  rw [map_sum]
  exact (sum_congr rfl fun i _ => he i).trans (Equiv.sum_comp f.site
    (fun i => atSite i (g • exchange + (u/2) • (charge*charge))))

theorem ground (ho : Function.Injective o) (h : Ground (H o J g u) ω) :
    Ground (H o J g u) (ω.comp (f.act o).toLinearMap) := by
  have ha (X : Op V) : ω.comp (f.act o).toLinearMap X = ω (f.act o X) := rfl
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · rw [ha,map_one,h.1.1.1]
  · intro X
    rw [ha,ha,f.transpose]
    exact h.1.1.2.1 _
  · intro X
    rw [ha,map_mul,f.transpose]
    exact h.1.1.2.2 _
  · have hq : f.act o (totalQ V) = totalQ V := f.on_total ho evenCharge
    rw [ha,map_mul,hq,h.1.2]
  · intro ρ hρ
    rw [ha,f.on_H ho]
    exact h.2 _ hρ

theorem ground_act (ho : Function.Injective o) (hi : Insulator (H o J g u) d u)
    (h : Ground (H o J g u) ω) (A : Op V) : ω (f.act o A) = ω A := by
  obtain ⟨_,_,v,_,_,_,_,_,uniq,_⟩ := hi
  exact DFunLike.congr_fun ((uniq _ (f.ground ho h)).trans (uniq ω h).symm) A

end Motion

theorem Shell.local_mean {D : Type} [Fintype D] [Nonempty D] {next : V → D → V}
    (hs : Shell J next) (ho : Function.Injective o) (hi : Insulator (H o J g u) d u)
    (h : Ground (H o J g u) ω) {A : Atom} (ha : EvenLocal A) (i : V) :
    (∑ j, ω (atSite j A))/Fintype.card V = ω (atSite i A) := by
  have he (j : V) : ω (atSite j A) = ω (atSite i A) := by
    obtain ⟨f,hf⟩ := hs.nodes i j
    rw [← hf,← f.on_site ho i ha,f.ground_act ho hi h]
  have : Nonempty V := ⟨i⟩
  simp only [he,sum_const,nsmul_eq_mul,card_univ]
  field_simp

def LocalResponse (ω : Op V →ₗ[ℝ] ℝ) (p g d : ℝ) : Prop :=
  (∀ i, p ≤ ω (P i)) ∧ ∀ f : V → ℝ,
    ω (M f) = 0 ∧ ((4:ℕ):ℝ)*d*ω (M f * M f) ≤ g * ∑ i, f i^2

theorem Shell.singlet_variance {D : Type} [Fintype D] [Nonempty D] {next : V → D → V}
    (hs : Shell J next) (ho : Function.Injective o) (hi : Insulator (H o J g u) d u)
    (h : Ground (H o J g u) ω) (hg : 0 ≤ g) {p : ℝ} (hp : p ≤ meanSinglet ω) :
    LocalResponse ω p g d := by
  exact ⟨fun i => hp.trans_eq (hs.local_mean ho hi h evenP i),
    fun f => gap_magnetic o J g hs.refl hg hi f h⟩

theorem honey_local (L : ℕ) (g u : ℝ) (hg : 9 ≤ g) (hu : 0 ≤ u)
    (ω : Op (Honey L) →ₗ[ℝ] ℝ) (hw : Ground (H (ordering _) (honeyJ L) g u) ω) :
    LocalResponse ω (13/14) g (g-177/20) := by
  have hi := honey_uniform g u hg hu L
  exact (honey_shell L).singlet_variance (o := ordering (Honey L)) (d := g-177/20)
    (ω := ω) (p := 13/14) (ordering_injective (Honey L)) hi hw
    (by linarith) (honey_strong L g u hg hu ω hw).1

theorem cube_local (m : ℕ) (g u : ℝ) (hg : 18 ≤ g) (hu : 0 ≤ u)
    (ω : Op (Cube m) →ₗ[ℝ] ℝ) (hw : Ground (H (ordering _) (cubeJ m) g u) ω) :
    LocalResponse ω (26/27) g (g-177/10) := by
  have hi := cube_uniform g u hg hu m
  exact (cube_shell m).singlet_variance (o := ordering (Cube m)) (d := g-177/10)
    (ω := ω) (p := 26/27) (ordering_injective (Cube m)) hi hw
    (by linarith) (cube_strong m g u hg hu ω hw).1

end Kondo
