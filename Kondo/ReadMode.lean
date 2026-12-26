module

public import Kondo.MeasPhys

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Readout

variable {V : Type} [Fintype V] {J K U : V → V → ℝ} {η f g v w e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ}

def Eigen (K U : V → V → ℝ) (e : V → ℝ) :=
  (∀ k l, (∑ i, U k i * U l i) = if k = l then 1 else 0) ∧
  (∀ i j, (∑ k, U k i * U k j) = if i = j then 1 else 0) ∧
  ∀ k i, (∑ j, K i j * (U k i-U k j)) = e k * U k i

def dir (η v : V → ℝ) := M (fun i => v i * η i)
def scale (U : V → V → ℝ) (f : V → ℝ) := fun k i => f k * U k i

theorem dir_sum (η v : V → ℝ) :
    dir η v = ∑ i, v i • (η i • atSite i locZ) := by simp only [dir,M,smul_smul]

theorem output_spec (η : V → ℝ) (U : V → V → ℝ) (f g : V → ℝ) (i : V) :
    output η (scale U f) (scale U g) i =
      ∑ k, U k i • ((f k*g k) • dir η (U k)) := by
  simp only [output,dir,M,scale,Finset.smul_sum,smul_smul]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem Eigen.project (h : Eigen K U e) (A : V → Op V) (k : V) :
    (∑ i, U k i • (∑ l, U l i • A l)) = A k := by
  simp only [Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul,h.1,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,↓reduceIte]

theorem Eigen.quadratic (h : Eigen K U e) (k : V) :
    fee K (scale U g k) = e k * (g k)^2/2 := by
  simp only [fee,scale,Nat.cast_ofNat]
  have hh (i j : V) : K i j * (g k * U k i - g k * U k j) * (g k * U k i/2) =
      K i j * (U k i-U k j) * (U k i * ((g k)^2/2)) := by ring
  simp only [hh,← Finset.sum_mul,h.2.2]
  simp_rw [show ∀ i, e k * U k i * (U k i * (g k ^ 2 / 2)) =
    U k i * U k i * (e k * g k^2/2) by intro; ring]
  rw [← Finset.sum_mul,h.1,ite_eq_left rfl,one_mul]

end Readout

end Kondo
