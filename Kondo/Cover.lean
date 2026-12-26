module

public import Kondo.Periphery

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B C F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}


/-- Multipliers for a pair of empty endpoints, left empty only, right
empty only, and both occupied. -/
structure Bill where
  both : ℝ
  left : ℝ
  right : ℝ
  neither : ℝ

def Bill.fee (f : Bill) (a b : Tag) :=
  if a = 0 then (if b = 0 then f.both else f.left)
  else if b = 0 then f.right else f.neither

def Bill.swap (f : Bill) : Bill := ⟨f.both,f.right,f.left,f.neither⟩

def usual (d : Tariff) (s : ℝ) : Bill := ⟨d.space s,1+s,1+s,1⟩
def once (s : ℝ) : Bill := ⟨1+s,1,0,0⟩
def twice : Bill := ⟨1,0,0,0⟩

def Cover (d : Tariff) (i j : V) (F : Op V) (f : Bill) : Prop :=
  ∀ I : Pattern V, ∀ A : Op V, block I * A = A →
    gaugeSum d.w (F * A) ≤ f.fee (I i) (I j) * d.w I * vacNorm A

variable {f : Bill}

theorem Cover.swap (hc : Cover d i j F f) : Cover d j i F f.swap := by
  intro I A ha
  have he : f.fee (I i) (I j) = f.swap.fee (I j) (I i) := by
    by_cases hi : I i = 0 <;> by_cases hj : I j = 0 <;>
      simp [Bill.fee,Bill.swap,hi,hj]
  rw [← he]
  exact hc I A ha

theorem Cover.pay (hc : Cover d i j F f) (h : i ≠ j)
    (hx : Periphery i j I X) {a b : Tag} (ha : partAt i a * X = X)
    (hb : partAt j b * X = X) :
    gaugeSum d.w (F * X) ≤ d.remote I i j * (f.fee a b * d.edge a b * vacNorm X) := by
  apply (hc _ _ (hx.column ha hb)).trans
  rw [d.w_split _ h,d.remote_update,Function.update_self,Function.update_of_ne h,
    Function.update_self]
  exact le_of_eq (by ring)

theorem Cover.QQ (hc : Cover d i j F f) (v : d.Valid) (h : i ≠ j)
    (hx : Periphery i j I X) (hi : Q i * X = X) (hj : Q j * X = X) :
    gaugeSum d.w (F * X) ≤ d.remote I i j * (f.neither * d.y * vacNorm X) := by
  simpa [Bill.fee,Tariff.edge,rate,v.q_mul] using
    hc.pay h hx (a := 2) (b := 2) (by rw [partAt_two,hi]) (by rw [partAt_two,hj])

theorem split_occ (hi : occ i * X = X) : P i * X + T i * X = X := by
  rw [← add_mul,← occ_parts,hi]

theorem split_norm (hi : occ i * X = X) :
    vacNorm (P i * X)^2 + vacNorm (T i * X)^2 = vacNorm X^2 := by
  rw [← quad_P,← quad_T,← map_add,← occ_parts,quad_kept hi]

theorem Cover.Sa (hc : Cover d i j F f) (v : d.Valid) (h : i ≠ j)
    (hx : Periphery i j I X) (hi : occ i * X = X) {b : Tag} (hj : partAt j b * X = X) :
    gaugeSum d.w (F * X) ≤ d.remote I i j *
    (f.fee 0 b * d.edge 0 b * vacNorm (P i * X) +
     f.fee 1 b * d.edge 1 b * vacNorm (T i * X)) := by
  have he (a : Tag) : gaugeSum d.w (F * (partAt i a * X)) ≤
      d.remote I i j * (f.fee a b * d.edge a b * vacNorm (partAt i a * X)) := by
    apply hc.pay h (X := partAt i a * X) (hx.keep _)
    · rw [← mul_assoc,part_at_mul,ite_eq_left rfl]
    · rw [← mul_assoc,show partAt j b * partAt i a = partAt i a * partAt j b from
        disjoint_sites h.symm _ _,mul_assoc,hj]
  conv_lhs => rw [← split_occ hi,mul_add]
  apply (gauge_add v.nonneg _ _).trans
  rw [mul_add]
  apply add_le_add
  · simpa only [partAt_zero] using he 0
  · simpa only [partAt_one] using he 1

theorem Cover.SQ (hc : Cover d i j F f) (v : d.Valid) (h : i ≠ j)
    (hx : Periphery i j I X) (hi : occ i * X = X) (hj : Q j * X = X) :
    gaugeSum d.w (F * X) ≤ d.remote I i j *
    (f.left * d.q * vacNorm (P i * X) + f.neither * (d.x*d.q) * vacNorm (T i * X)) := by
  simpa [Bill.fee,Tariff.edge,rate] using hc.Sa v h hx hi
    (b := 2) (by rw [partAt_two,hj])

theorem Cover.SS (hc : Cover d i j F f) (v : d.Valid) (h : i ≠ j)
    (hx : Periphery i j I X) (hi : occ i * X = X) (hj : occ j * X = X) :
    gaugeSum d.w (F * X) ≤ d.remote I i j *
      (f.both * vacNorm (P i * P j * X) +
      f.right * d.x * vacNorm (T i * P j * X) +
      (f.left * d.x * vacNorm (P i * T j * X) +
      f.neither * d.x^2 * vacNorm (T i * T j * X))) := by
  have he (b : Tag) := hc.Sa v h (X := partAt j b * X) (hx.swap.keep _).swap
    (by rw [← mul_assoc,show occ i * partAt j b = partAt j b * occ i by
          rw [occ_site]; exact disjoint_sites h _ _,mul_assoc,hi])
    (b := b) (by rw [← mul_assoc,part_at_mul,ite_eq_left rfl])
  conv_lhs => rw [← split_occ hj,mul_add]
  apply (gauge_add v.nonneg _ _).trans
  rw [mul_add]
  apply add_le_add
  · simpa [Bill.fee,Tariff.edge,rate,mul_assoc] using he 0
  · simpa [Bill.fee,Tariff.edge,rate,mul_assoc,sq] using he 1

end Kondo
