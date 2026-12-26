module

public import Kondo.ShiftLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

def fieldCost (K : V → V → ℝ) (η : V → ℝ) (g : ℝ) :=
  sSup (insert (0:ℝ) (Set.range fun i => g^2 * ((((5:ℕ):ℝ)/((4:ℕ):ℝ)) * incidence K η i)))

theorem field_le (K : V → V → ℝ) (η : V → ℝ) (g : ℝ) (i : V) :
    g^2 * ((5/4) * incidence K η i) ≤ fieldCost K η g :=
  le_csSup (((Set.finite_range _).insert (0:ℝ)).bddAbove) (Set.mem_insert_of_mem _
    (Set.mem_range_self i))

def slopeTotal (J K : V → V → ℝ) (s u d m k : ℝ) (r : V → ℝ) :=
  ((3:ℕ):ℝ) * ∑ i, slopeLoss J K s u d m k r i

theorem rate_affine (J K : V → V → ℝ) (s u d m k : ℝ) (r : V → ℝ) :
    slopeTotal J K s u d m k r = slopeTotal J K 0 u d m k r +
      s * (slopeTotal J K 1 u d m k r - slopeTotal J K 0 u d m k r) := by
  simp only [slopeTotal,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold slopeLoss; ring

theorem fixed_rate (J K : V → V → ℝ) (g u a b ρ d m k : ℝ) (η : V → ℝ)
    (U : Matrix V V ℝ) (e : V → ℝ) (hb : 0 ≤ b) (hd : 0 < d)
    (ha : ∀ i, g^2 * ((5/4) * incidence K η i) ≤ a)
    (hc : ∀ s ∈ Set.Icc 0 g, ForceChoice U e s u a b ρ m k) :
    ∃ p, RateBound J K η g u U e p ∧
      p g - p 0 = g * slopeTotal J K (g/2) u d m k (bandLoss U e b ρ m) := by
  let R := fun s => slopeTotal J K s u d m k (bandLoss U e b ρ m)
  let p := fun t : ℝ => t * R 0 + t^2 * ((R 1 - R 0)/2)
  refine ⟨p,⟨by unfold p; fun_prop,?_⟩,?_⟩
  · intro s hs
    refine ⟨R s,?_,a,b,ρ,d,m,k,hb,hd,ha,hc s hs,le_rfl⟩
    have he : R s = R 0 + s * (R 1 - R 0) := rate_affine _ _ _ _ _ _ _ _
    rw [he]
    convert ((hasDerivAt_id' s).mul_const (R 0)).add
      (((hasDerivAt_id' s).pow 2).mul_const ((R 1 - R 0)/2)) using 1
    norm_num
    ring
  have he : R (g/2) = R 0 + g/2 * (R 1 - R 0) := rate_affine _ _ _ _ _ _ _ _
  change p g - p 0 = g * R (g/2)
  rw [he]
  unfold p
  ring

def basicRate (J K : V → V → ℝ) (η : V → ℝ) (g u b ρ d : ℝ)
    (U : Matrix V V ℝ) (e : V → ℝ) :=
  slopeTotal J K (g/((2:ℕ):ℝ)) u d (((3:ℕ):ℝ)*g/((4:ℕ):ℝ)+u/((2:ℕ):ℝ)) (g+u/((4:ℕ):ℝ)+fieldCost K η g)
    (bandLoss U e b ρ (((3:ℕ):ℝ)*g/((4:ℕ):ℝ)+u/((2:ℕ):ℝ)))

theorem basic_rate (J K : V → V → ℝ) (η : V → ℝ) (g u b ρ d : ℝ)
    (U : Matrix V V ℝ) (e : V → ℝ) (hb : 0 ≤ b) (hd : 0 < d) :
    ∃ p, RateBound J K η g u U e p ∧ p g - p 0 = g * basicRate J K η g u b ρ d U e := by
  apply fixed_rate J K g u (fieldCost K η g) b ρ d (3*g/4+u/2) (g+u/4+fieldCost K η g)
    η U e hb hd (field_le K η g)
  intro s hs
  simp only [ForceChoice,Nat.cast_ofNat]
  exact Or.inl ⟨by linarith [hs.2],by linarith [hs.2]⟩

end Kondo
