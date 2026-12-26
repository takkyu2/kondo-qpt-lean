module

public import Kondo.DuoFlow
public import Kondo.SliceView

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



variable {V T : Type} [Fintype V] [Fintype T] {o : T → ℕ}
  {A : Op V} {C : T → Op V} {t k d : ℝ} {i j : T}

def pairControl (A : Op V) (C : T → Op V) (t : ℝ) (i j : T) (d : ℝ) :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ b c : Bool,
    Cap (anti (view b (moving A C t i s)) (view c (moving A C t j r))) d

theorem first_bound (o : T → ℕ) (ht : 0 ≤ t) (h : pairControl A C t i j d)
    {s x : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) (b c : Bool) :
    Cap (anti (view b (moving A C t i s)) (view c (singletonFlow A C o t j x))) ((1-x)*(t*d)) := by
  have hd (r : ℝ) : HasDerivAt (singletonFlow A C o t j) ((-t) • moving A C t j r) r :=
    strip_first o A C t j r
  have hh := commuted_cap (fun r => view_deriv c (hd r))
    (by rw [flow_one,view_zero]) hx (fun r hr => h s hs r hr b c)
  rwa [abs_neg,abs_of_nonneg ht] at hh

theorem anti_single (o : T → ℕ) (ht : 0 ≤ t) (h : pairControl A C t i j d) (b c : Bool) :
    Cap (anti (view b (singletonFlow A C o t i 0)) (view c (singletonFlow A C o t j 0)))
      (t^2*d) := by
  have hd (s : ℝ) : HasDerivAt (singletonFlow A C o t i) ((-t) • moving A C t i s) s :=
    strip_first o A C t i s
  have hh (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) := first_bound o ht h hs
    (Set.left_mem_Icc.mpr zero_le_one) b c
  have he : ∀ X Y : Op V, anti X Y = anti Y X := fun _ _ => add_comm _ _
  rw [he]
  have hu := commuted_cap (fun s => view_deriv b (hd s)) (by rw [flow_one,view_zero])
    (Set.left_mem_Icc.mpr zero_le_one)
    (X := view c (singletonFlow A C o t j 0)) (d := t*d)
    (fun s hs => by rw [he];simpa using hh s hs)
  simpa only [sub_zero,one_mul,abs_neg,abs_of_nonneg ht,sq,mul_assoc] using hu

theorem double_error (ho : Function.Injective o) (ht : 0 ≤ t)
    (h : pairControl A C t j i d) :
    Cap (doubleFlow A C o t i j 0 - singletonFlow A C o t i 0 * singletonFlow A C o t j 0)
      (t^2*d/2) := by
  have hd := (h 0 (Set.left_mem_Icc.mpr zero_le_one) 0 (Set.left_mem_Icc.mpr zero_le_one)
    false false).1
  apply strip_square (excess_deriv ho A C t i j) (by rw [flow_two,flow_one,zero_mul,sub_zero])
    (by positivity)
  intro s hs
  apply ((first_bound o ht h hs hs false false).scale t).mono
  rw [abs_of_nonneg ht]
  exact le_of_eq (by ring)

end Pulse

end Kondo
