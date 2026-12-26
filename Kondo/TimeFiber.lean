module

public import Kondo.TimeMap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {T W : Type} [DecidableEq T] [DecidableEq W]
  {S R : Finset (T × W)} {A : Finset T} {i : T}

/-- A choice of one pair of paths for each occupied label. -/
def distinct (S : Finset (T × W)) := Set.InjOn Prod.fst (S : Set (T × W))
def roots (S : Finset (T × W)) := S.image Prod.fst

omit [DecidableEq W] in
theorem root_mem {x : T × W} (hx : x ∈ S) : x.1 ∈ roots S := mem_image_of_mem _ hx

omit [DecidableEq W] in
theorem root_none (h : i ∉ roots S) (d : W) : (i,d) ∉ S := fun hx => h (root_mem hx)

@[simp] theorem roots_insert (x : T × W) (S : Finset (T × W)) :
    roots (insert x S) = insert x.1 (roots S) := image_insert _ _ _

theorem distinct.add (hs : distinct S) (hi : i ∉ roots S) (d : W) :
    distinct (insert (i,d) S) := by
  rw [distinct,coe_insert,Set.injOn_insert (show (i,d) ∉ (S : Set (T × W)) from root_none hi d)]
  exact ⟨hs,fun hx => hi (mem_image.mpr hx)⟩

theorem distinct.drop (hs : distinct S) (x : T × W) (hx : x ∈ S) :
    distinct (S.erase x) ∧ roots (S.erase x) = (roots S).erase x.1 := by
  refine ⟨Set.InjOn.mono (coe_subset.mpr (erase_subset _ _)) hs,?_⟩
  ext i
  rw [roots,roots,mem_image,mem_erase,mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    exact ⟨fun h => hne (hs hy hx h),y,hy,rfl⟩
  · rintro ⟨hne,y,hy,rfl⟩
    exact ⟨y,mem_erase.mpr ⟨fun h => hne (congrArg Prod.fst h),hy⟩,rfl⟩

variable [Fintype T] [Fintype W]

def lifts (W : Type) [Fintype W] [DecidableEq W] (A : Finset T) :=
  univ.filter (fun S : Finset (T × W) => distinct S ∧ roots S = A)

@[simp] theorem mem_lifts : S ∈ lifts W A ↔ distinct S ∧ roots S = A := by simp [lifts]

theorem lift_sum {B : Type} [AddCommMonoid B] (G : Finset (T × W) → B)
    (hi : i ∉ A) :
    ∑ S ∈ lifts W (insert i A), G S =
      ∑ d : W, ∑ R ∈ lifts W A, G (insert (i,d) R) := by
  symm
  let f := fun x : W × Finset (T × W) => insert (i,x.1) x.2
  rw [← sum_product univ (lifts W A) (fun x => G (f x))]
  refine sum_bij (fun x _ => f x) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d,S⟩ h
    obtain ⟨hs,he⟩ := mem_lifts.mp (mem_product.mp h).2
    exact mem_lifts.mpr ⟨hs.add (he.symm ▸ hi) d,by simp [f,he]⟩
  · rintro ⟨d,S⟩ h ⟨e,R⟩ k he
    have hs := (mem_lifts.mp (mem_product.mp h).2).2
    have hr := (mem_lifts.mp (mem_product.mp k).2).2
    change insert (i,d) S = insert (i,e) R at he
    have hh := mem_insert.mp (he ▸ mem_insert_self (i,d) S : (i,d) ∈ insert (i,e) R)
    have hd := (Prod.mk.inj (hh.resolve_right (root_none (hr.symm ▸ hi) d))).2
    subst e
    have hx := congrArg (fun U : Finset (T × W) => U.erase (i,d)) he
    simp only [erase_insert (root_none (hs.symm ▸ hi) d),
      erase_insert (root_none (hr.symm ▸ hi) d)] at hx
    rw [hx]
  · intro S h
    obtain ⟨hs,he⟩ := mem_lifts.mp h
    obtain ⟨⟨j,d⟩,hj,he'⟩ := mem_image.mp
      (show i ∈ roots S from he.symm ▸ mem_insert_self _ _)
    change j = i at he'
    subst j
    obtain ⟨hr,hx⟩ := hs.drop (i,d) hj
    rw [he,erase_insert hi] at hx
    exact ⟨(d,S.erase (i,d)),mem_product.mpr ⟨mem_univ _,mem_lifts.mpr ⟨hr,hx⟩⟩,insert_erase hj⟩

end Polymer

end Kondo
