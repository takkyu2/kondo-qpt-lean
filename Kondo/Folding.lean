module

public import Kondo.Rewire

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

abbrev Bits (V : Type) := V → Bool
abbrev Mat (V : Type) := Matrix (Bits V) (Bits V) ℝ
abbrev ArrayM (V : Type) := Bits V → Mat V

/-- The bits are the localized spin up, electron up, and down-spin hole. -/
def basis : Bool → Bool → Bool → Orb
  | false, true, true => 0
  | true, false, false => 1
  | true, true, true => 2
  | false, false, false => 3
  | true, false, true => 4
  | false, false, true => 5
  | true, true, false => 6
  | false, true, false => 7

def spin (p : Orb) := decide (p = 1 ∨ p = 2 ∨ p = 4 ∨ p = 6)
def up (p : Orb) := decide (p = 0 ∨ p = 2 ∨ p = 6 ∨ p = 7)
def hole (p : Orb) := decide (p = 0 ∨ p = 2 ∨ p = 4 ∨ p = 5)

theorem basis_spin (s a b : Bool) : spin (basis s a b) = s := by
  cases s <;> cases a <;> cases b <;> rfl
theorem basis_up (s a b : Bool) : up (basis s a b) = a := by
  cases s <;> cases a <;> cases b <;> rfl
theorem basis_hole (s a b : Bool) : hole (basis s a b) = b := by
  cases s <;> cases a <;> cases b <;> rfl

theorem basis_recover (p : Orb) : basis (spin p) (up p) (hole p) = p := by
  fin_cases p <;> rfl

def unpack (s a b : Bits V) : Config V := fun i => basis (s i) (a i) (b i)

def arrange (V : Type) : (Bits V × Bits V × Bits V) ≃ Config V where
  toFun p := unpack p.1 p.2.1 p.2.2
  invFun p := (spin ∘ p,up ∘ p,hole ∘ p)
  left_inv p := by
    rcases p with ⟨s,a,b⟩
    exact Prod.ext (funext fun i => basis_spin _ _ _)
      (Prod.ext (funext fun i => basis_up _ _ _) (funext fun i => basis_hole _ _ _))
  right_inv p := funext fun _ => basis_recover _

def sig (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem sig_sq (b : Bool) : sig b * sig b = 1 := by cases b <;> norm_num [sig]

theorem parity_basis (s a b : Bool) : parity (basis s a b) = -(sig a * sig b) := by
  cases s <;> cases a <;> cases b <;> norm_num [basis,parity,sig]

omit [Fintype V] in
theorem unpack_at (s a b : Bits V) (i : V) (p q r : Bool) :
    Function.update (unpack s a b) i (basis p q r) =
    unpack (Function.update s i p) (Function.update a i q) (Function.update b i r) := by
  funext j
  by_cases h : j = i <;> simp [unpack,h]

theorem unpack_sum {R : Type} [AddCommMonoid R] (f : Config V → R) :
    ∑ x, f x = ∑ s, ∑ a, ∑ b, f (unpack s a b) := by
  rw [← Equiv.sum_comp (arrange V) f]
  simp only [Fintype.sum_prod_type]
  rfl

def sProd (x : Bits V) : ℝ := ∏ j, sig (x j)
def before (o : V → ℕ) (i : V) (x : Bits V) := ∏ j, if o j < o i then sig (x j) else 1
def after (o : V → ℕ) (i : V) (x : Bits V) := ∏ j, if o i < o j then sig (x j) else 1
def offset (o : V → ℕ) (i : V) := ∏ j, if o j < o i then (-1 : ℝ) else 1

theorem before_sq (o : V → ℕ) (i : V) (a : Bits V) :
    before o i a * before o i a = 1 := by
  rw [before,← prod_mul_distrib]
  exact prod_eq_one fun _ _ => by split <;> simp

@[simp] theorem sProd_sq (a : Bits V) : sProd a * sProd a = 1 := by
  simp only [sProd,← prod_mul_distrib,sig_sq,prod_const_one]

theorem offset_sq (o : V → ℕ) (i : V) : offset o i * offset o i = 1 := by
  rw [offset,← prod_mul_distrib]
  exact prod_eq_one fun _ _ => by split <;> simp

theorem split_sign (ho : Function.Injective o) (i : V) (x : Bits V) :
    sProd x = before o i x * after o i x * sig (x i) := by
  rw [← prod_ite_eq' univ i (fun i => sig (x i)) |>.trans (ite_eq_left (mem_univ i))]
  simp only [sProd,before,after,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rcases lt_trichotomy (o i) (o j) with h|h|h
  · simp [h,not_lt.mpr h.le,ne_of_apply_ne o h.ne']
  · simp [ho h]
  · simp [h,not_lt.mpr h.le,ne_of_apply_ne o h.ne]

theorem lead_unpack (o : V → ℕ) (i : V) (s a b : Bits V) :
    lead o i (unpack s a b) = offset o i * before o i a * before o i b := by
  simp only [lead,offset,before,← prod_mul_distrib,unpack,parity_basis]
  exact prod_congr rfl fun _ _ => by split <;> ring

end Fold
end Kondo
