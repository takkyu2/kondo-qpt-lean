module

public import Kondo.AxisCoord
public import Kondo.AxisTwo

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Axis

open Real DOS Reverse Bloch Coil
open scoped ComplexConjugate

variable {N n m p q L : ℕ} {h s d r t : ℝ} {u a z c w : ℂ}


def Tri {α : Type} (a b i j : α) :=
  (i=a ∧ j=a) ∨ (i=a ∧ j=b) ∨ (i=b ∧ j=a)
def Hex {α : Type} (a b c i j : α) :=
  (i=a ∧ j=b) ∨ (i=b ∧ j=a) ∨ (i=a ∧ j=c) ∨ (i=c ∧ j=a) ∨
  (i=b ∧ j=c) ∨ (i=c ∧ j=b)

theorem Tri.map {α β : Type} {a b i j : α} (h : Tri a b i j) (f : α → β) :
    Tri (f a) (f b) (f i) (f j) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Tri]

theorem Hex.map {α β : Type} {a b c i j : α} (h : Hex a b c i j) (f : α → β) :
    Hex (f a) (f b) (f c) (f i) (f j) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Hex]

variable {f : ZMod N → ZMod N → ℝ} {a b c i j p : ZMod N}

theorem Perm.hex (h : Perm f p) (hs : a+b+c=p) (hv : Hex a b c i j) :
    f i j = f a b := by
  have he : f a b = f c b := by rw [h.turn a b,← hs]; ring_nf
  have ht : f b a = f c a := by rw [h.turn b a,← hs]; ring_nf
  rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact h.swap _ _
  · exact (h.swap _ _).trans (ht.symm.trans (h.swap _ _))
  · exact ht.symm.trans (h.swap _ _)
  · exact (h.swap _ _).trans he.symm
  · exact he.symm

theorem Perm.tri (h : Perm f p) (hs : a+a+b=p) (hv : Tri a b i j) :
    f i j = f a a := by
  apply h.hex hs
  rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Hex]

theorem nearA {i j : ℤ} (hi : i<2) (hj : j<2) (hk : 0-i-j<2) :
    (i=0 ∧ j=0) ∨ Tri 1 (-2) i j ∨ Hex 1 0 (-1) i j := by
  have h1 : -2 ≤ i := by omega
  have h2 : -2 ≤ j := by omega
  interval_cases i <;> interval_cases j <;> norm_num at hk <;> norm_num [Tri,Hex]

theorem nearB {i j : ℤ} (hi : i<3) (hj : j<3) (hk : 1-i-j<3) :
    Tri 0 1 i j ∨ Tri 1 (-1) i j ∨ Tri 2 (-3) i j ∨
      Hex 2 0 (-1) i j ∨ Hex 2 1 (-2) i j := by
  have h1 : -3 ≤ i := by omega
  have h2 : -3 ≤ j := by omega
  interval_cases i <;> interval_cases j <;> norm_num at hk <;> norm_num [Tri,Hex]

end Axis

end Kondo
