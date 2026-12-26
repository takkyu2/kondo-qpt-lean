module

public import Kondo.MajPair
public import Kondo.Bond

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I : Pattern V}
  {A B : Op V} {Y Z : Atom} {η : V → ℝ}


theorem bond_symm (o : V → ℕ) (i j : V) : bond o i j = bond o j i :=
  add_comm _ _

@[simp] theorem bond_trans (o : V → ℕ) (i j : V) : (bond o i j)ᵀ = bond o i j := by
  simp [bond,link,add_comm]

theorem maj_bond (ho : Function.Injective o) (h : i ≠ j) :
    bond o i j = (-1/2 : ℝ) • ∑ m : Leg,
      phase m • (maj o i m * maj o j (opposite m)) := by
  rw [bond,link,link,← neg_add,← Finset.sum_add_distrib,Fintype.sum_prod_type,
    neg_div,neg_smul,Finset.smul_sum]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [Fintype.sum_bool,add_comm _ (phase (s,false) • _),leg_pair o h ho s]

theorem odd_sandwich (o : V → ℕ) (h : i ≠ j)
    {a b d e : Atom} (ha : Graded true a) (hd : Graded true d)
    (hY : EvenLocal Y) (hZ : EvenLocal Z) :
    (place o i true a * place o j true b)ᵀ * (atSite i Y * atSite j Z) *
      (place o i true d * place o j true e) =
    atSite i (aᵀ * Y * d) * atSite j (bᵀ * Z * e) := by
  have h1 : atSite j Z * place o i true d = place o i true d * atSite j Z := by
    rw [place_true,← mul_assoc,← jw_even o i j hZ,mul_assoc,disjoint_sites h.symm,mul_assoc]
  have h2 : EvenLocal (aᵀ * Y * d) := by
    simpa [Graded,EvenLocal] using ((ha.transpose.mul (even_graded hY)).mul hd)
  have h3 : place o j true bᵀ * atSite i (aᵀ * Y * d) =
      atSite i (aᵀ * Y * d) * place o j true bᵀ := by
    symm
    rw [place_true,← mul_assoc,← jw_even o j i h2,mul_assoc (jw o j),disjoint_sites h,mul_assoc (jw o j)]
  have he (l : V) (X F W : Atom) : place o l true X * atSite l F * place o l true W =
      atSite l (X * F * W) := by
    rw [← place_false o l F,place_mul,place_mul]
    rfl
  rw [transpose_mul,place_trans,place_trans,← mul_assoc _ (place o i true d),
    mul_assoc _ (atSite i Y * atSite j Z),mul_assoc (atSite i Y),h1,
    ← mul_assoc (atSite i Y),← mul_assoc _ _ (atSite j Z),mul_assoc (place o j true bᵀ),
    ← mul_assoc (place o i true aᵀ),he,h3,mul_assoc,mul_assoc,← mul_assoc _ (atSite j Z),he]

theorem maj_sandwich (o : V → ℕ) (h : i ≠ j) (hY : EvenLocal Y)
    (hZ : EvenLocal Z) (m n : Leg) :
    (maj o i m * maj o j (opposite m))ᵀ * (atSite i Y * atSite j Z) *
      (maj o i n * maj o j (opposite n)) =
    atSite i (mGram Y m n) * atSite j (mGram Z (opposite m) (opposite n)) := by
  have hh (l : Leg) : Graded true (maj0 l) := by
    simp only [Graded,sign_true,neg_smul,one_smul,maj0_odd]
  exact odd_sandwich o h (hh m) (hh n) hY hZ

theorem pair_gram (ho : Function.Injective o) (h : i ≠ j)
    (hY : EvenLocal Y) (hZ : EvenLocal Z) :
    bond o i j * (atSite i Y * atSite j Z) * bond o i j =
    (1/4 : ℝ) • ∑ m : Leg, ∑ n : Leg, (phase m * phase n) •
      (atSite i (mGram Y m n) * atSite j (mGram Z (opposite m) (opposite n))) := by
  conv_lhs =>
    lhs
    lhs
    rw [← bond_trans]
  rw [maj_bond ho h,transpose_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    smul_smul,show (-1 / 2 : ℝ) * (-1 / 2) = 1/4 by norm_num,
    transpose_sum,Finset.sum_mul,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [transpose_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,
    maj_sandwich o h hY hZ]

end Kondo
