module

public import Kondo.SpinVal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix NNReal
open MeasureTheory ProbabilityTheory Real

namespace Kondo

namespace Readout

variable {I : Type} [Fintype I] {V : Type} [Fintype V] {T : Type} [Fintype T]
  {η : V → ℝ} {K : V → V → ℝ}
  {F G : T → V → ℝ} {v : Config V → ℝ} {ω : Op V →ₗ[ℝ] ℝ}

def fee (K : V → V → ℝ) (f : V → ℝ) :=
  ∑ i, ∑ j, K i j * (f i-f j) * (f i/((2:ℕ):ℝ))

omit [Fintype V] in
theorem update_field (G : T → V → ℝ) (y : T → ℝ) (k : T) (t : ℝ) (i : V) :
    drive G (Function.update y k t) i =
      drive G (Function.update y k 0) i + G k i*t := by
  unfold drive
  rw [← sum_erase_add _ _ (mem_univ k),← sum_erase_add _ (fun x => G x i *
    Function.update y k 0 x) (mem_univ k)]
  simp only [Function.update_self,mul_zero,add_zero]
  congr 1
  exact sum_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]

theorem quad (K : V → V → ℝ) (η : V → ℝ) (G : T → V → ℝ) :
    Quad (fun x y => adjusted K η x (drive G y)) (fun k => fee K (G k)) := by
  intro x y k
  let f := drive G (Function.update y k 0)
  refine ⟨adjusted K η x f,∑ i, ∑ j,
    K i j * ((G k j-G k i)*(η i*spinVal i x-f i/2)-(f j-f i)*G k i/2),?_⟩
  intro t
  simp only [adjusted,update_field G y k t,fee,Nat.cast_ofNat,Finset.sum_mul,← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by dsimp [f]; ring

end Readout

end Kondo
