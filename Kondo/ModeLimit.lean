module

public import Kondo.BasisLap
public import Kondo.ModeFit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Readout

variable {V : Type} [Fintype V] {J K U : V → V → ℝ} {η f g v w e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ}

theorem load_nn (hs : ∀ i j, 0 ≤ K i j * (η i*η j*zz ω i j)) (v : V → ℝ) :
    0 ≤ load K η ω v :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hs i j) (sq_nonneg _)

theorem Eigen.limit (h : Eigen K U e) (hk : ∀ i j, K i j = K j i) (hn : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, 0 ≤ K i j * (η i*η j*zz ω i j))
    {δ : ℝ} (ht : ∀ F G : V → V → ℝ,
      ω (gain K η F G) - damage F K η ω - ∑ k, fee K (G k) ≤ δ)
    (x c : V → ℝ) (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1/2) (hc : ∀ k, 0 < c k) :
    ∑ k, e k * x k * mass η ω (U k) ≤
      δ + ∑ k, price (c k) (e k) (x k) (load K η ω (U k)) := by
  choose a b hab hcost using fun k =>
    pay (hc k) (h.pos hk hn k) (load_nn hs (U k)) (hx k).1 (hx k).2
  rw [← sub_le_iff_le_add,← sum_sub_distrib]
  apply le_trans _ (h.read hs ht a b)
  exact sum_le_sum fun k _ => by rw [hab k]; exact sub_le_sub_left (hcost k) _

theorem Eigen.weigh (h : Eigen K U e) (hk : ∀ i j, K i j = K j i) (hn : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, 0 ≤ K i j * (η i*η j*zz ω i j))
    {δ : ℝ} (ht : ∀ F G : V → V → ℝ,
      ω (gain K η F G) - damage F K η ω - ∑ k, fee K (G k) ≤ δ)
    (w c : V → ℝ) (hw : ∀ k, 0 ≤ w k ∧ w k ≤ e k/2) (hc : ∀ k, 0 < c k) :
    ∑ k, w k * mass η ω (U k) ≤
      δ + ∑ k, price (c k) (e k) (w k/e k) (load K η ω (U k)) := by
  let x := fun k => w k/e k
  have hx (k : V) : e k*x k = w k ∧ 0 ≤ x k ∧ x k ≤ 1/2 := by
    dsimp only [x]
    obtain ⟨hl,hu⟩ := hw k
    rcases (h.pos hk hn k).eq_or_lt with he|he
    · rw [← he]
      have hh : w k = 0 := by linarith
      simp [hh]
    · exact ⟨mul_div_cancel₀ _ he.ne',div_nonneg hl he.le,(div_le_iff₀ he).mpr (by linarith)⟩
  exact le_trans (le_of_eq (sum_congr rfl fun k _ => by rw [(hx k).1]))
    (h.limit hk hn hs ht x c (fun k => (hx k).2) hc)

end Readout

end Kondo
