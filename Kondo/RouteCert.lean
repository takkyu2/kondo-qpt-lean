module

public import Kondo.RouteCodes
public import Kondo.RouteWeights

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

def CheckE (a : ℕ → ℕ) (l v : ℕ) : Prop :=
  (1000*v+1)*24^l*8*24494898 ≤ totE a l * 10^19
def CheckO (a : ℕ → ℕ) (l v : ℕ) : Prop :=
  (1000*v+1)*28^l*112*26457514 ≤ totO a l * 10^19

instance (a : ℕ → ℕ) (l v : ℕ) : Decidable (CheckE a l v) := by unfold CheckE; infer_instance
instance (a : ℕ → ℕ) (l v : ℕ) : Decidable (CheckO a l v) := by unfold CheckO; infer_instance

theorem root6 : √(6:ℝ) ≤ 24494898/10^7 := by
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]

theorem root7 : √(7:ℝ) ≤ 26457514/10^7 := by
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]

theorem CheckE.pay {v : ℕ} {a : ℕ → ℕ} {b : ℕ → ℝ} (he : CheckE a l v)
    (hb : ∀ i, b i = a i / (6:ℝ)^i) :
    ((1000*v+1:ℝ)/10^12) * 8 * √6 ≤ payE b l := by
  have ht : (1000*v+1:ℝ)*24^l*8*24494898 ≤ totE a l * (10:ℝ)^19 := by
    unfold CheckE at he
    exact_mod_cast he
  apply (mul_le_mul_of_nonneg_left root6 (by positivity : 0 ≤ (1000*v+1:ℝ)/10^12*8)).trans
  rw [payE_code a _ hb,le_div_iff₀ (by positivity)]
  linarith only [ht]

theorem CheckO.pay {v : ℕ} {a : ℕ → ℕ} {b : ℕ → ℝ} (he : CheckO a l v)
    (hb : ∀ i, b i = a i / (7:ℝ)^i) :
    ((1000*v+1:ℝ)/10^12) * 28 * √7 ≤ payO b l := by
  have ht : (1000*v+1:ℝ)*28^l*112*26457514 ≤ totO a l * (10:ℝ)^19 := by
    unfold CheckO at he
    exact_mod_cast he
  apply (mul_le_mul_of_nonneg_left root7 (by positivity : 0 ≤ (1000*v+1:ℝ)/10^12*28)).trans
  rw [payO_code a _ hb,le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  linarith only [ht]

end Routes

end Kondo
