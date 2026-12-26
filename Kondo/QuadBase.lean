module

public import Kondo.BitNorm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



/-- Exact two-term expansion with a continuous second coefficient at zero. -/
def Quad {E : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (P : ℝ → E) (A B C : E) :=
  ∃ D : ℝ → E, ContinuousAt D 0 ∧ D 0 = C ∧ ∀ s : ℝ, P s = A + s • B + s^2 • D s

namespace Quad

variable {E F : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    {P Q : ℝ → E} {A B C U V W : E}

theorem at_zero (h : Quad P A B C) : P 0 = A := by
  obtain ⟨D,_,_,he⟩ := h
  simpa using he 0

theorem const (A : E) : Quad (fun _ => A) A 0 0 :=
  ⟨fun _ => 0,continuousAt_const,rfl,fun _ => by simp⟩

theorem affine (A B : E) : Quad (fun s => A + s • B) A B 0 :=
  ⟨fun _ => 0,continuousAt_const,rfl,fun _ => by simp⟩

theorem image (h : Quad P A B C) (f : E →ₗ[ℝ] F) (hf : Continuous f) :
    Quad (fun s => f (P s)) (f A) (f B) (f C) := by
  obtain ⟨D,hd,h0,he⟩ := h
  exact ⟨fun s => f (D s),hf.continuousAt.comp hd,by simp only [h0],fun s => by simp [he]⟩

theorem add [ContinuousAdd E] (h : Quad P A B C) (k : Quad Q U V W) :
    Quad (fun s => P s + Q s) (A+U) (B+V) (C+W) := by
  obtain ⟨D,hd,h0,he⟩ := h
  obtain ⟨L,hL,h1,hf⟩ := k
  refine ⟨fun s => D s + L s,hd.add hL,by simp only [h0,h1],?_⟩
  intro s
  simp only [he,hf,smul_add]
  abel

theorem sum [ContinuousAdd E] {T : Type} (r : Finset T) {p : T → ℝ → E}
    {x y z : T → E} (h : ∀ i ∈ r, Quad (p i) (x i) (y i) (z i)) :
    Quad (fun s => ∑ i ∈ r, p i s) (∑ i ∈ r, x i) (∑ i ∈ r, y i) (∑ i ∈ r, z i) := by
  induction r using Finset.induction_on with
  | empty => simpa using (const (0:E))
  | @insert i r hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem fixed [ContinuousSMul ℝ E] {p : ℝ → ℝ} {x y z : ℝ} (h : Quad p x y z) (A : E) :
    Quad (fun s => p s • A) (x • A) (y • A) (z • A) := by
  obtain ⟨D,hd,h0,he⟩ := h
  refine ⟨fun s => D s • A,hd.smul continuousAt_const,by simp only [h0],?_⟩
  intro s
  simp only [he,add_smul,smul_eq_mul,mul_smul]

theorem monomial (a : ℝ) (n : ℕ) :
    Quad (fun s => s^n * a) (if n=0 then a else 0) (if n=1 then a else 0)
      (if n=2 then a else 0) := by
  match n with
  | 0 => simpa using const a
  | 1 => simpa using affine (0:ℝ) a
  | 2 => exact ⟨fun _ => a,continuousAt_const,by simp,fun _ => by simp⟩
  | n+3 =>
    refine ⟨fun s => s^(n+1)*a,by fun_prop,?_,?_⟩
    · simp
    intro s
    simp only [show n+3 ≠ 0 by omega,show n+3 ≠ 1 by omega,↓reduceIte,zero_add,smul_zero]
    rw [smul_eq_mul,show n+3 = 2+(n+1) by omega,pow_add,mul_assoc]

end Quad

end Pulse

end Kondo
