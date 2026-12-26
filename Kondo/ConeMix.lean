module

public import Kondo.ConeAnti
public import Kondo.ConeSeries
public import Kondo.ConeBill

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

theorem charge_pair {x y : ℝ} {L : Op V} (ho : Function.Injective o)
    (hj : ∀ i j, J i j = J j i) (he : L = H o J g u) (h : LocalCost o L r)
    (hx : |x| *(2*r) ≤ 1/39) (hy : |y| *(2*r) ≤ 1/39) (i j : Label V) (m n : ℕ) :
    Cap (anti (ray L (leg o i) x m) (ray L (leg o j) y n)) (toll J i.1 j.1 (m,n)) := by
  by_cases hw : (reach J ^ (m+n)) i.1 j.1 = 0
  · have hz : anti (ray L (leg o i) x m) (ray L (leg o j) y n) = 0 := by
      subst L
      have h0 := nest_zero ho hj g u i j m n hw
      refine Eq.trans ?_ (show (x^m / m.factorial) • (y^n / n.factorial) •
          anti (Slab.nest (H o J g u) m (leg o i)) (Slab.nest (H o J g u) n (leg o j)) = 0
        by rw [h0,smul_zero,smul_zero])
      simp only [ray,anti,smul_add,smul_mul_assoc,mul_smul_comm,smul_comm (y^n / _)]
    rw [hz]
    exact Cap.zero.mono (toll_nn _ _ _)
  have h1 : (1:ℝ) ≤ (reach J ^ (m+n)) i.1 j.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hw
  by_cases hp : (m,n) = ((0,0) : ℕ × ℕ)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    simp only [ray,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]
    apply (cap_anti_leg ho i j).mono
    simpa only [toll,↓reduceIte,Nat.add_zero,pow_zero,one_mul] using h1
  have hi := ray_cap h ho i m hx
  have hj' := ray_cap h ho j n hy
  apply ((hi.mul hj').add (hj'.mul hi)).mono
  rw [toll,ite_eq_right hp]
  dsimp only
  rw [pow_add]
  nlinarith only [mul_le_mul_of_nonneg_left h1 (by positivity :
    0 ≤ ((1:ℝ)/39)^m * ((1:ℝ)/39)^n)]

end Pulse

end Kondo
