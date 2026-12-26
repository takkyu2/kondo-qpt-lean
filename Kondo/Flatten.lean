module

public import Kondo.Weave

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

def wave (o : V → ℕ) (η : V → ℝ) : (Config V → ℝ) →ₗ[ℝ] ArrayM V where
  toFun v s := .of fun a b => phase o η s a b * v (unpack s a b)
  map_add' x y := by ext; simp [mul_add]
  map_smul' t x := by ext; simp [mul_left_comm]

theorem wave_entry (o : V → ℕ) (η : V → ℝ) (v : Config V → ℝ) (s a b : Bits V) :
    wave o η v s a b = phase o η s a b * v (unpack s a b) := rfl

def join (o : V → ℕ) (η : V → ℝ) (X : ArrayM V) (z : Config V) :=
  phase o η (spin ∘ z) (up ∘ z) (hole ∘ z) * X (spin ∘ z) (up ∘ z) (hole ∘ z)

omit [Fintype V] in
theorem recover (s a b : Bits V) :
    spin ∘ unpack s a b = s ∧ up ∘ unpack s a b = a ∧ hole ∘ unpack s a b = b :=
  ⟨funext fun _ => basis_spin _ _ _,funext fun _ => basis_up _ _ _,
    funext fun _ => basis_hole _ _ _⟩

theorem join_entry (o : V → ℕ) (η : V → ℝ) (X : ArrayM V) (s a b : Bits V) :
    join o η X (unpack s a b) = phase o η s a b * X s a b := by
  obtain ⟨p,q,r⟩ := recover s a b
  rw [join,p,q,r]

def pairM {S I : Type} [Fintype S] [Fintype I] (X Y : S → Matrix I I ℝ) :=
  ∑ s, trace ((X s)ᵀ * Y s)

theorem pairM_entry {S I : Type} [Fintype S] [Fintype I] (X Y : S → Matrix I I ℝ) :
    pairM X Y = ∑ s, ∑ i, ∑ j, X s i j * Y s i j := by
  simp only [pairM,trace,diag_apply,Matrix.mul_apply,transpose_apply]
  exact sum_congr rfl fun _ _ => sum_comm

variable (hp : ∀ i, η i * η i = 1)
include hp

theorem wave_join (o : V → ℕ) (X : ArrayM V) :
    wave o η (join o η X) = X := by
  ext s a b
  rw [wave_entry,join_entry,← mul_assoc,phase_sq hp,one_mul]

theorem join_wave (o : V → ℕ) (v : Config V → ℝ) :
    join o η (wave o η v) = v := by
  funext z
  obtain ⟨⟨s,a,b⟩,rfl⟩ := (arrange V).surjective z
  change join o η (wave o η v) (unpack s a b) = v (unpack s a b)
  rw [join_entry,wave_entry,← mul_assoc,phase_sq hp,one_mul]

theorem wave_inj (o : V → ℕ) : Function.Injective (wave o η) :=
  fun _ _ h => by simpa only [join_wave hp] using congrArg (join o η) h

theorem wave_pair (o : V → ℕ) (x y : Config V → ℝ) :
    pairM (wave o η x) (wave o η y) = x ⬝ᵥ y := by
  rw [pairM_entry,dotProduct,unpack_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    by rw [wave_entry,wave_entry,mul_mul_mul_comm,phase_sq hp,one_mul]

theorem source (o : V → ℕ) (v : Config V → ℝ) (s a b : Bits V) :
    v (unpack s a b) = phase o η s a b * wave o η v s a b := by
  rw [wave_entry,← mul_assoc,phase_sq hp,one_mul]

end Fold
end Kondo
