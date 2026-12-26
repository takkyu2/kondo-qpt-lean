module

public import Kondo.CWalkRaise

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

open MeasureTheory Set CWalk Reverse

def evenTerm (n : ℕ) := raised 6 n
def oddTerm (n : ℕ) (s : ℝ) := CWalk.weight 7 (n+1) s / 7

def payE (b : ℕ → ℝ) (l : ℕ) := ∑ i ∈ range l, conv b i * (wall i/(i+1:ℝ))
def payO (b : ℕ → ℝ) (l : ℕ) := ∑ i ∈ range l, conv b i * wall (i+1)

theorem even_int (b : ℕ → ℝ) (l : ℕ) : IntegrableOn (series b evenTerm l) (Ioi 0) :=
  series_int _ (fun _ => raised_int (by norm_num : (0:ℝ)<6) _) _

theorem even_price (b : ℕ → ℝ) (l : ℕ) :
    (∫ s in Ioi 0, series b evenTerm l s) = π/(4*√6)*payE b l := by
  have hp : (0:ℝ) < 6 := by norm_num
  simp only [series,evenTerm,integral_finsetSum _ (fun i _ => (raised_int hp i).const_mul
    (conv b i)),integral_const_mul,raised_integral hp,payE,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem odd_int (b : ℕ → ℝ) (l : ℕ) : IntegrableOn (series b oddTerm l) (Ioi 0) :=
  series_int _ (fun i => (weight_int (by norm_num : (0:ℝ)<7) (i+1)).div_const 7) _

theorem odd_price (b : ℕ → ℝ) (l : ℕ) :
    (∫ s in Ioi 0, series b oddTerm l s) = π/(14*√7)*payO b l := by
  have hp : (0:ℝ) < 7 := by norm_num
  simp only [series,oddTerm,integral_finsetSum _ (fun i _ =>
    ((weight_int hp (i+1)).div_const 7).const_mul (conv b i)),integral_const_mul,
    integral_div,weight_integral hp,payO,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Routes

end Kondo
