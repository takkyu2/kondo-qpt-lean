module

public import Kondo.Resid

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {s : ℝ}

/-- The equation also holds for the auxiliary Hamiltonians with an added
interaction acting only on the localized spins. -/
def Eom (A : Op V) (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) : Prop :=
  ∀ i t, comm (c o i t) A = -(∑ j, J i j • c o j t) + force o g u i t

theorem H_eom (ho : Function.Injective o) :
    Eom (H o J g u) o J g u := fun i t => comm_H_c ho i t

theorem Eom.extend (h : Eom A o J g u) (B : Op V) (hb : ∀ i t, comm (c o i t) B = 0) :
    Eom (A+B) o J g u := by
  intro i t
  rw [← h]
  have hh := comm_eq.mp (hb i t)
  rw [comm,comm,mul_add,add_mul,hh]
  abel

def electrons (o : V → ℕ) (t : Bool) := fun i => c o i t

def sources (o : V → ℕ) (g u : ℝ) (t : Bool) := fun i => force o g u i t

def localLine (o : V → ℕ) (j : V) (t : Bool) := fun i => atSite j locZ * c o i t

def spinSource (A : Op V) (o : V → ℕ) (g u : ℝ) (j : V) (t : Bool) := fun i =>
  atSite j locZ * force o g u i t + comm (atSite j locZ) A * c o i t

theorem Eom.spin (h : Eom A o J g u) (j : V) (t : Bool) (i : V) :
    comm (localLine o j t i) A = -(∑ k, J i k • localLine o j t k) +
      spinSource A o g u j t i := by
  unfold localLine spinSource
  rw [comm_left,h,mul_add,mul_neg,Finset.mul_sum]
  simp only [mul_smul_comm,add_assoc]

namespace Levels

variable (L : Levels A) (w : Weights (Config V))

theorem on_family {X U : V → Op V} (hj : ∀ i j, J i j = J j i)
    (h : ∀ i, comm (X i) A = -(∑ k, J i k • X k) + U i) :
    L.gen * L.cols w X = -(L.cols w X * hopping J) + L.cols w U := by
  rw [← L.cols_comm]
  simp_rw [h]
  rw [cols_add,cols_free _ _ hj]

theorem on_c (hj : ∀ i j, J i j = J j i) (h : Eom A o J g u) (t : Bool) :
    L.gen * L.cols w (electrons o t) =
      -(L.cols w (electrons o t) * hopping J) + L.cols w (sources o g u t) :=
  L.on_family w hj fun i => h i t

theorem on_spin (hj : ∀ i j, J i j = J j i) (h : Eom A o J g u) (j : V) (t : Bool) :
    L.gen * L.cols w (localLine o j t) =
      -(L.cols w (localLine o j t) * hopping J) + L.cols w (spinSource A o g u j t) :=
  L.on_family w hj (h.spin j t)

end Levels

end Kondo
