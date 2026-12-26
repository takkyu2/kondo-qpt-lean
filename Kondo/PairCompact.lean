module

public import Kondo.PairShort
public import Kondo.PairPeriod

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

def record (L : ℕ) (g a : ℝ) (ω : Op (Honey L) →ₗ[ℝ] ℝ) :=
  table (raw (Z L g a) ω)

theorem endpoint {ω : Op (Honey L) →ₗ[ℝ] ℝ}
    (hd : TimeBound (ordering _) (honeyJ L) ω g a 1260 605250) (s t : Bool) (x : Pt) :
    |record L g a ω s t x - honeySign (s,x)*honeySign (t,0)*
      zz ω (honeyMod L (s,x)) (honeyMod L (t,0))| ≤ 605250*a := by
  rw [record,table,← mul_sub,abs_mul,abs_mul,
    show |honeySign (s,x)| = 1 by cases s <;> simp [honeySign],
    show |honeySign (t,0)| = 1 by cases t <;> simp [honeySign],one_mul,one_mul]
  exact hd.2.2 _ _

theorem endpoint_cap {ω : Op (Honey L) →ₗ[ℝ] ℝ} (hω : State ω)
    (hd : TimeBound (ordering _) (honeyJ L) ω g a 1260 605250) (s t : Bool) (x : Pt) :
    |record L g a ω s t x| ≤ 605250*a+1/4 := by
  have he := endpoint hd s t x
  have hx := hω.zz_abs (honeyMod L (s,x)) (honeyMod L (t,0))
  cases s <;> cases t <;> simp only [honeySign,Bool.false_eq_true,↓reduceIte,neg_mul,
    mul_neg,one_mul,neg_neg] at he <;> rw [abs_le] <;> constructor <;>
    linarith only [abs_le.mp he,abs_le.mp hx]

theorem extract (X : ℕ → Plane.Table) (C : ℝ)
    (hb : ∀ᶠ n in atTop, ∀ s t x, |X n s t x| ≤ C) :
    ∃ B : Plane.Table, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ s t x, Tendsto (fun n => X (ψ n) s t x) atTop (𝓝 (B s t x)) := by
  have hc : IsCompact (Set.Icc (fun _ _ : Bool => fun _ : Pt => -C)
    (fun _ _ : Bool => fun _ : Pt => C)) := isCompact_Icc
  have hh : ∀ᶠ n in atTop, X n ∈ Set.Icc (fun _ _ : Bool => fun _ : Pt => -C)
      (fun _ _ : Bool => fun _ : Pt => C) := by
    filter_upwards [hb] with n hn
    exact ⟨fun s t x => (abs_le.mp (hn s t x)).1,fun s t x => (abs_le.mp (hn s t x)).2⟩
  obtain ⟨Y,_,ψ,hψ,hy⟩ := hc.tendsto_subseq' hh.frequently
  exact ⟨Y,ψ,hψ,fun s t x => tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hy s) t) x⟩

end Pairing

end Kondo
