module

public import Kondo.CoilTail

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Coil

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d : ℝ} {u a : ℂ}


theorem capI (hn : 160 ≤ n) (hv : n+2<N) :
    0.47*Reverse.delta N n ≤ cI N n-cI N (n+1) ∧
    cI N n-cI N (n+1) ≤ 0.5*Reverse.delta N n ∧
    0.47*Reverse.delta N n ≤ cI N (n+1)/(n+1:ℝ) ∧
    cI N (n+1)/(n+1:ℝ) ≤ 0.5*Reverse.delta N n := by
  obtain ⟨hl,hu⟩ := ratio hn (by omega : n+1<N)
  obtain ⟨ha,hb⟩ := next_delta hn hv
  have hd : mom N n=mom N (n+1)+Reverse.delta N n := by unfold Reverse.delta; ring
  have ht := mul_le_mul_of_nonneg_right (show (160:ℝ) ≤ n by exact_mod_cast hn) (delta_nn N n)
  rw [le_div_iff₀ (by positivity : (0:ℝ)<n+1),div_le_iff₀ (by positivity : (0:ℝ)<n+1)]
  unfold cI
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hb,hd,hl,hu,ht,delta_nn N n]

theorem capEV (hn : 160 ≤ n) (hv : n+2<N) :
    Reverse.delta N n ≤ cE N n ∧ cE N n ≤ 1.5*Reverse.delta N n ∧
    5*Reverse.delta N n ≤ cV N n ∧ cV N n ≤ 6.5*Reverse.delta N n := by
  obtain ⟨ha,hb,hc,hd⟩ := capI hn hv
  unfold cV cE
  rw [mul_div_assoc]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hb,hc,hd,delta_nn N n]

theorem capC (hn : 160 ≤ n) (hv : n+3<N) :
    0.9*Reverse.delta N n ≤ cC N (n+1)/(n+1:ℝ) ∧
    cC N (n+1)/(n+1:ℝ) ≤ Reverse.delta N n := by
  obtain ⟨hl,hu⟩ := ratio hn (by omega : n+1<N)
  obtain ⟨ha,hb⟩ := next_delta hn (by omega : n+2<N)
  obtain ⟨hc,hd⟩ := (capEV (by omega : 160 ≤ n+1) hv).2.2
  have ht := mul_le_mul_of_nonneg_right (show (160:ℝ) ≤ n by exact_mod_cast hn) (delta_nn N n)
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  unfold cC cI
  constructor <;> linarith only [ha,hb,hc,hd,hl,hu,ht,delta_nn N n]

theorem capWZ (hn : 160 ≤ n) (hv : n+3<N) :
    0 ≤ cW N n ∧ cW N n ≤ 13*Reverse.delta N n ∧
    0 ≤ cZ N n ∧ cZ N n ≤ 8*Reverse.delta N n := by
  obtain ⟨ha,hb,hc,hd⟩ := capEV hn (by omega : n+2<N)
  obtain ⟨he,hf⟩ := capC hn hv
  unfold cW cZ
  rw [mul_div_assoc,mul_div_assoc]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hb,hc,hd,he,hf,delta_nn N n]

end Coil

end Kondo
