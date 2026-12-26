module

public import Kondo.NoiseTensor

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick

variable {I J D V : Type} {C : I → I → ℝ} {G H : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r s b m t : ℝ}

variable [Fintype V] [Fintype D] {q : I → ℕ} {L : I → I → ℝ}

theorem join_le {x : V → ℝ} {y : D → ℝ} (hx : size x ≤ b) (hy : size y ≤ r) :
    size (Sum.elim x y) ≤ b+r := by
  have hb := (nonneg x).trans hx
  have hr := (nonneg y).trans hy
  apply le_of_sq_le_sq _ (add_nonneg hb hr)
  rw [size_sq,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  have he := pow_le_pow_left₀ (nonneg _) hx 2
  have hf := pow_le_pow_left₀ (nonneg _) hy 2
  rw [size_sq] at he hf
  linarith only [he,hf,mul_nonneg hb hr]

def Tri.sub (h : Tri V C q b) (l : Gram D L r) : Tri (V ⊕ D) (C-L) q (b+r) where
  left i := Sum.elim (h.left i) (fun k => -l.left i k)
  right j := Sum.elim (h.right j) (l.right j)
  pos := add_nonneg h.pos l.pos
  rows i := join_le (h.rows i) (by simpa [size] using l.left_le i)
  cols j := join_le (h.cols j) (l.right_le j)
  eq i j hij := by
    rw [Pi.sub_apply,Pi.sub_apply,← h.eq _ _ hij,← l.eq,dotProduct_comm (l.right j)]
    simp [dotProduct,Fintype.sum_sum_type,sub_eq_add_neg]

theorem Tri.difference (h : Tri V C q b) (l : Gram D L r)
    (hc : ∀ x y, C y x = -C x y) : Gaussian (C-L) (b+r+(b+r)) :=
  (h.sub l).gaussian (fun x y => by
    simp only [Pi.sub_apply,hc x y,l.skew x y]
    ring)

theorem gram_gaussian (l : Gram D L r) : Gaussian L (r+r) :=
  Tri.gaussian (V := D) (q := fun _ => 0)
    ⟨l.left,l.right,l.pos,fun i j _ => (dotProduct_comm ..).trans (l.eq i j),l.left_le,l.right_le⟩
    l.skew

end Noise

end Kondo
