module

public import Kondo.EdgeFlow
public import Kondo.EdgeScore
public import Kondo.Tracks

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Clifford Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J L : V → V → ℝ} {η f b c : V → ℝ} {σ : W → ℝ}

omit [Fintype V] in
theorem bridge_cost (hw : Wall L η l r σ) (f : V → ℝ) :
    (∑ i, (bridge L l r σ f i)^2) = acrossCost L l r f := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [bridge,mul_assoc,mul_pow,pow_two (σ i),hw.sign,one_mul]
  exact fun j _ h => by simp [hw.match' i j h.symm]

theorem all_edges {o : V → ℕ} (ho : Function.Injective o)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hs : ∀ i j, L i j = L j i) (hL : ∀ i j, L i j ≠ 0 → L i j = J i j)
    (ht : ∀ i j, L i j ≠ 0 → Tracks J L η i j)
    (g u : ℝ) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : n ≠ 0) (f : V → ℝ) :
    let Z := slabTrace o J g u a n
    (Z (twist L η f))^2 ≤ Real.exp ((n:ℝ)/a^2 * edges L f / 2) * (Z 0)^2 := by
  let Z := slabTrace o J g u a n
  let p : ℝ := (n:ℝ)/a^2
  let E := fun z => -merit p (edges L z) (Z (twist L η z))
  obtain ⟨z,hz,he,hm⟩ := min_bad E (edges L) f
  have flat (i j : V) (hij : L i j ≠ 0) : z i = z j := by
    obtain ⟨_,W,l,r,σ,hw,hv,k,rfl,rfl⟩ := ht i j hij
    let _ := Fintype.ofInjective l hw.injL
    obtain ⟨b,c,hd⟩ := clones hw.sides z
    obtain ⟨hb,hc⟩ := children hw.sides hd hz
    by_contra hne
    apply (hv.drop hs hd k hij hne).not_ge
    apply hm b hb c hc
    obtain ⟨hl,hr,hb',hc'⟩ := twist_clones hv hs hL hd
    have ht' := slab_reflect hw hp ho hj g u ha hn _ _ _ _ hl hr hb' hc'
    dsimp only at ht'
    rw [bridge_cost hv] at ht'
    have h := merit_avg (split_cost hv hs hd) ht'
    simp only [E,Z,p]
    linarith only [h]
  have h0 (i j : V) : L i j = 0 ∨ z i = z j := or_iff_not_imp_left.mpr (flat i j)
  have hz0 : edges L z = 0 :=
    sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rcases h0 i j with h|h <;> simp [h]
  have htz : twist L η z = 0 := by
    funext i
    simp only [twist,Pi.zero_apply]
    apply mul_eq_zero_of_right
    exact sum_eq_zero fun j _ => by rcases h0 i j with h|h <;> simp [h]
  simp only [E,hz0,htz,neg_le_neg_iff,merit,mul_zero,inv_one,zero_div,Real.exp_zero,
    one_mul,neg_div,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at he
  exact he

end Pulse

end Kondo
