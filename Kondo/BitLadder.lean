module

public import Kondo.BitStep

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T D I : Type} [Fintype T] [Fintype D] {o p : T → ℕ}

/-- Ordered products applied to a seed, with one auxiliary occupancy per label. -/
def ladder (o : T → ℕ) (A : T → Matrix D D ℝ) (B : Matrix D I ℝ)
    (x : Bits T) : Matrix D I ℝ :=
  (measure (fun y : Bits T => count y)).wf.fix (C := fun _ => Matrix D I ℝ)
    (fun z recu => if h : ∃ i, z i = true then
        before o h.choose z • (A h.choose * recu (flip h.choose z)
          (Nat.lt_of_succ_le (drop h.choose_spec).le))
      else B) x

theorem ladder_unfold (o : T → ℕ) (A : T → Matrix D D ℝ) (B : Matrix D I ℝ)
    (x : Bits T) : ladder o A B x =
  if h : ∃ i, x i = true then
    before o h.choose x • (A h.choose * ladder o A B (flip h.choose x))
  else B := by
  unfold ladder
  rw [WellFounded.fix_eq]

theorem ladder_spec (ho : Function.Injective o)
    {A : T → Matrix D D ℝ} (ha : ∀ i j, A i * A j = -(A j * A i))
    (B : Matrix D I ℝ) (x : Bits T) :
    ∀ i, x i = true → ladder o A B x = before o i x • (A i * ladder o A B (flip i x)) := by
  induction x using (measure (fun y : Bits T => count y)).wf.induction with
  | h x ih =>
    intro i hi
    have he : ∃ j, x j = true := ⟨i,hi⟩
    rw [ladder_unfold,dite_eq_left he]
    exact ladder_eq ho ha he.choose_spec hi (fun y hy => ih y hy)

theorem phases (ho : Function.Injective o) (hp : Function.Injective p)
    {d : T → ℝ} (hd : ∀ i, d i * d i = 1) :
    ∃ u : Bits T → ℝ, u (down T) = 1 ∧ (∀ x, u x * u x = 1) ∧
      ∀ (x : Bits T) i, x i = true →
        before o i x * u x * d i = before p i x * u (flip i x) := by
  let A := fun i => d i • mode p i true
  have ha (i j : T) : A i * A j = -(A j * A i) := by
    by_cases h : i=j
    · subst j; simp [A,nil_mode]
    simp only [A,smul_mul_assoc,mul_smul_comm,mode_opp hp h,smul_neg,smul_smul,mul_comm (d i)]
  let B : Matrix (Bits T) Unit ℝ := Matrix.of fun _ _ => 1
  let u := fun x => ladder o A B x x ()
  have h0 : u (down T) = 1 := by
    dsimp only [u]
    rw [ladder_unfold]
    simp [down,B]
  have hs (x : Bits T) (i : T) (hi : x i = true) :
      u x = before o i x * (d i * (before p i x * u (flip i x))) := by
    dsimp only [u]
    rw [ladder_spec ho ha B x i hi]
    simp [A,Matrix.mul_apply,mode,hi,mul_assoc]
  refine ⟨u,h0,step_induction _ (by rw [h0,one_mul]) ?_,?_⟩
  · intro x i hi ih
    rw [hs x i hi,mul_mul_mul_comm,before_sq,one_mul,mul_mul_mul_comm,hd,one_mul,
      mul_mul_mul_comm,before_sq,one_mul,ih]
  intro x i hi
  rw [hs x i hi,← mul_assoc,before_sq,one_mul,mul_comm _ (d i),← mul_assoc,hd,one_mul]

end Pulse

end Kondo
