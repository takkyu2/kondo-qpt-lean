module

public import Kondo.HotChange
public import Kondo.HotAverage

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

theorem Region.turn (l : Region o J η g u T h) {a d : ℝ}
    (hw : Bound o (effect o J η g u T h) d) (hx : Inside o S X) (ha : Cap X a)
    (hi : i ∈ S) (k : Keys) :
    |effect o J η g u T h ((U o i k)ᵀ * X * U o i k) - effect o J η g u T h X| ≤
      (2*d*2^S.card*a + h*a) / 7 := by
  obtain ⟨C,hc,he⟩ := U_local o i k
  have hr := U_ortho o i k
  have hu := Cap.ortho (mul_eq_one_comm.mp hr)
  have hy : GradedOn o S (bit k.1) ((U o i k)ᵀ * X) := by
    rw [he,place_trans]
    exact (on_site l.inj hc.transpose hi).mul_inside hx
  have hb : Cap ((U o i k)ᵀ * X) a := by simpa only [one_mul] using hu.tr.mul ha
  have hp : GradedOn o {i} (bit k.1) (U o i k) := by
    rw [he]
    exact on_site l.inj hc (mem_singleton_self _)
  have hf : Confined o {i} (U o i k) := by
    rw [he]
    exact Confined.put hc (mem_singleton_self _)
  have ht := l.exchange hw hy hb hf hp hu
  rwa [← mul_assoc (U o i k),hr,one_mul] at ht

theorem Region.boost (l : Region o J η g u T h) {d : ℝ}
    (hw : Bound o (effect o J η g u T h) d) :
    Bound o (effect o J η g u T h) (d*(4/5)+h/5) := by
  have hd := hw.1
  have hh := l.pos
  refine ⟨by positivity,fun S X a hx ha => ?_⟩
  have ha0 := ha.1
  rcases S.eq_empty_or_nonempty with he|⟨i,hi⟩
  · subst S
    have hm := Inside.compress l.inj hx
    simp only [emptyAt_nil,one_mul,mul_one] at hm
    rw [hm,effect,gap,LinearMap.sub_apply,map_smul,map_smul,l.state.1,l.state0.1,
      sub_self,abs_zero]
    positivity
  refine le_trans ?_ (induced hd hh ha0 hi)
  have ht := hw.2 _ _ _ (lump_inside l.inj hx hi) (lump_cap ha o i)
  rw [lump,map_sum,mul_comm (Fintype.card Keys : ℝ),← mul_assoc] at ht
  exact average ht (l.turn hw hx ha hi)

end Hot

end Kondo
