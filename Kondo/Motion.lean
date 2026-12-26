module

public import Kondo.Relocate
public import Kondo.Coarse

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

/-- A signed permutation preserving the physical hopping coefficients. -/
structure Motion {V : Type} (J : V → V → ℝ) where
  site : Equiv.Perm V
  sign : V → ℝ
  sq : ∀ i, sign i * sign i = 1
  hop : ∀ i j, J (site i) (site j) = J i j * (sign i * sign j)

namespace Motion

variable {V : Type} {J : V → V → ℝ}

def refl (J : V → V → ℝ) : Motion J where
  site := Equiv.refl V
  sign := fun _ => 1
  sq _ := one_mul _
  hop i j := by simp

def trans (f g : Motion J) : Motion J where
  site := f.site.trans g.site
  sign := fun i => f.sign i * g.sign (f.site i)
  sq i := by rw [mul_mul_mul_comm,f.sq,g.sq,one_mul]
  hop i j := by simp only [Equiv.trans_apply,g.hop,f.hop]; ring

def symm (f : Motion J) : Motion J where
  site := f.site.symm
  sign := fun i => f.sign (f.site.symm i)
  sq _ := f.sq _
  hop i j := by
    obtain ⟨i,rfl⟩ := f.site.surjective i
    obtain ⟨j,rfl⟩ := f.site.surjective j
    simp only [Equiv.symm_apply_apply,f.hop]
    rw [mul_assoc,mul_mul_mul_comm (f.sign i),f.sq,f.sq,one_mul,mul_one]

variable [Fintype V] {o : V → ℕ} (f : Motion J)

def act (o : V → ℕ) : Op V ≃ₐ[ℝ] Op V := transport o f.site f.sq

theorem transpose (A : Op V) : f.act o Aᵀ = (f.act o A)ᵀ := transport_trans o _ _ A

theorem on_site (ho : Function.Injective o) (i : V) {A : Atom} (ha : EvenLocal A) :
    f.act o (atSite i A) = atSite (f.site i) A := by
  simpa [act] using transport_place ho f.site f.sq i (even_graded ha)

theorem on_car (ho : Function.Injective o) (i : V) (s : Bool) :
    f.act o (c o i s) = f.sign i • c o (f.site i) s :=
  by simpa only [act,place_true,↓reduceIte,c] using transport_place ho f.site f.sq i (lower_odd s)

theorem on_link (ho : Function.Injective o) (i j : V) :
    f.act o (link o i j) = (f.sign i * f.sign j) • link o (f.site i) (f.site j) := by
  simp only [link,map_neg,map_sum,map_mul,f.transpose,f.on_car ho,transpose_smul,smul_mul_assoc,
    mul_smul_comm,smul_smul,smul_neg,Finset.smul_sum,mul_comm (f.sign j) (f.sign i)]

theorem kinetic_fix (ho : Function.Injective o) :
    f.act o (kinetic o J) = kinetic o J := by
  have he (i j : V) :
      f.act o (J i j • link o i j) = J (f.site i) (f.site j) • link o (f.site i) (f.site j) := by
    rw [map_smul,f.on_link ho,smul_smul,f.hop]
  simp only [kinetic_link,map_sum,he]
  exact (sum_congr rfl fun i _ => Equiv.sum_comp f.site (fun j => J (f.site i) j •
    link o (f.site i) j)).trans (Equiv.sum_comp f.site (fun i => ∑ j, J i j • link o i j))

theorem on_part (ho : Function.Injective o) (i : V) (a : Tag) :
    f.act o (partAt i a) = partAt (f.site i) a := f.on_site ho _ (part_even _)

theorem on_empty (ho : Function.Injective o) (s : Finset V) :
    f.act o (emptyAt s) = emptyAt (s.image f.site) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [image_insert,emptyAt_insert,emptyAt_insert,map_mul,ih,P,f.on_site ho i evenP]; rfl

end Motion
end Kondo
