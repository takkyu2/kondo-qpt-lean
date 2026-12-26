module

public import Kondo.PhysLeg

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse


variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

/-- Graded commutation of an odd observable with the algebra of site j. -/
def apart (o : V → ℕ) (j : V) (X : Op V) :=
  ∀ p B, Graded p B → X * place o j p B = signBit p • (place o j p B * X)

variable {i j k : V}

theorem apart.add (hx : apart o j X) (hy : apart o j Y) : apart o j (X+Y) := by
  intro p B h
  rw [add_mul,mul_add,hx p B h,hy p B h,smul_add]

theorem apart.sum {T : Type} [Fintype T] {f : T → Op V}
    (h : ∀ i, apart o j (f i)) : apart o j (∑ i, f i) := by
  intro p B hb
  simp only [Finset.sum_mul,Finset.mul_sum,fun i => h i p B hb,Finset.smul_sum]

theorem apart.comm (hx : apart o j X) {S : Finset V} (ha : Inside o S A) (hj : j ∉ S) :
    apart o j (Kondo.comm A X) := by
  intro p B h
  rw [Kondo.comm,sub_mul,mul_sub,mul_assoc A,mul_assoc X A,ha j hj p B h,hx p B h]
  simp only [smul_sub,mul_smul_comm]
  rw [← mul_assoc A,ha j hj p B h,mul_assoc,← mul_assoc X,hx p B h,smul_mul_assoc,mul_assoc]

theorem apart.link_comm (hi : apart o i X) (hk : apart o k X) :
    Kondo.link o i k * X = X * Kondo.link o i k := by
  have he (s : Bool) : X * ((c o i s)ᵀ * c o k s) = (c o i s)ᵀ * c o k s * X := by
    change X * ((place o i true (Kondo.lower s))ᵀ * place o k true (Kondo.lower s)) =
      (place o i true (Kondo.lower s))ᵀ * place o k true (Kondo.lower s) * X
    rw [place_trans,← mul_assoc,hi true _ (lower_odd s).transpose,sign_true,neg_one_smul,
      neg_mul,mul_assoc,hk true _ (lower_odd s),sign_true,neg_one_smul,mul_neg,neg_neg,mul_assoc]
  simp only [Kondo.link,neg_mul,mul_neg,Finset.sum_mul,Finset.mul_sum,he]

theorem apart.site_comm (hx : apart o i X) (g u : ℝ) :
    atSite i (vertex g u) * X = X * atSite i (vertex g u) := by
  simpa using (hx false _ (even_graded (vertex_even g u))).symm

theorem apart.leg (hx : apart o j X) (s b : Bool) :
    anti X (Pulse.leg o (j,s,b)) = 0 := by
  have hh {D : Atom} (hd : Graded true D) : anti X (place o j true D) = 0 := by
    rw [anti,hx true D hd,sign_true,neg_one_smul,neg_add_cancel]
  cases b
  · exact hh (lower_odd s)
  change anti X (place o j true (Kondo.lower s))ᵀ = 0
  rw [place_trans]
  exact hh (lower_odd s).transpose

end Pulse

end Kondo
