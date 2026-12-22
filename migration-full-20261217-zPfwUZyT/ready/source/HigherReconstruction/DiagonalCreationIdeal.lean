import HigherReconstruction.DiagonalKoszulComparison

/-!
# Elimination with creation homotopies: submodules and regularity

For an arbitrary complex E, let W(s,t) be I_s E plus the images of
the creation operators indexed by t. The annihilators L are not assumed
to commute with the differential. Their role is to split off one
creation image, so the next coordinate remains regular on the quotient.
-/

namespace HigherReconstruction.DiagonalCreation
noncomputable section
open DiagonalTower DiagonalPowerBoxes MvPowerSeries
universe u v w
variable {A : Type u} {J : Type v} [CommRing A]
    {E : Cochain.{max u v,w} (R A J)}

structure Data (E : Cochain.{max u v,w} (R A J)) where
  H : J → ∀ n, E.X (n+1) →ₗ[R A J] E.X n
  L : J → ∀ n, E.X n →ₗ[R A J] E.X (n+1)
  nil : ∀ i n x, H i n (H i (n+1) x) = 0
  anti : ∀ i j n x, H i n (H j (n+1) x) = -H j n (H i (n+1) x)
  cross : ∀ i j, i ≠ j → ∀ n x, L i n (H j n x) = -H j (n+1) (L i (n+1) x)
  split : ∀ i n x, L i n (H i n x) + H i (n+1) (L i (n+1) x) = x
  d : ∀ i n x, E.d n (H i n x) + H i (n+1) (E.d (n+1) x) = (X i : R A J) • x

namespace Data
variable (D : Data E)

def W (s : Finset J) (n : ℤ) : List J → Submodule (R A J) (E.X n)
  | [] => cut A (E.X n) s 0
  | j :: t => W s n t ⊔ LinearMap.range (D.H j n)

theorem cons_iff (s : Finset J) (n : ℤ) (j : J) (t : List J) (x : E.X n) :
    x ∈ D.W s n (j::t) ↔ ∃ y, x-D.H j n y ∈ D.W s n t := by
  rw [W,Submodule.mem_sup]
  constructor
  · rintro ⟨a,ha,_,⟨y,rfl⟩,rfl⟩
    exact ⟨y,by rw [add_sub_cancel_right]; exact ha⟩
  · rintro ⟨y,h⟩
    exact ⟨_,h,_,⟨y,rfl⟩,sub_add_cancel _ _⟩

theorem mem_next (s : Finset J) (n : ℤ) (j : J) (t : List J)
    {x : E.X n} (hx : x ∈ D.W s n t) : x ∈ D.W s n (j::t) :=
  (D.cons_iff _ _ _ _ _).mpr ⟨0,by rw [map_zero,sub_zero]; exact hx⟩

theorem image_mem (s : Finset J) (n : ℤ) (j : J) (t : List J) (x : E.X (n+1)) :
    D.H j n x ∈ D.W s n (j::t) :=
  (D.cons_iff _ _ _ _ _).mpr ⟨x,by rw [sub_self]; exact Submodule.zero_mem _⟩

theorem H_mem (s : Finset J) (n : ℤ) (i : J) (t : List J)
    {x : E.X (n+1)} (hx : x ∈ D.W s (n+1) t) : D.H i n x ∈ D.W s n t := by
  induction t generalizing x with
  | nil => exact cut_map (D.H i n) s 0 hx
  | cons j t ih =>
    obtain ⟨y,hy⟩ := (D.cons_iff _ _ _ _ _).mp hx
    have he := ih hy
    rw [map_sub,D.anti] at he
    exact (D.cons_iff _ _ _ _ _).mpr ⟨-D.H i (n+1) y,by rw [map_neg]; exact he⟩

theorem L_mem (s : Finset J) (n : ℤ) (i : J) (t : List J) (hi : i ∉ t)
    {x : E.X n} (hx : x ∈ D.W s n t) : D.L i n x ∈ D.W s (n+1) t := by
  induction t generalizing x with
  | nil => exact cut_map (D.L i n) s 0 hx
  | cons j t ih =>
    obtain ⟨hne,hi⟩ := not_or.mp (mt List.mem_cons.mpr hi)
    obtain ⟨y,hy⟩ := (D.cons_iff _ _ _ _ _).mp hx
    have he := ih hi hy
    rw [map_sub,D.cross i j hne] at he
    exact (D.cons_iff _ _ _ _ _).mpr ⟨-D.L i (n+1) y,by rw [map_neg]; exact he⟩

theorem strip (s : Finset J) (n : ℤ) (i : J) (t : List J) (hi : i ∉ t)
    {x : E.X (n+1)} (hx : D.H i n x ∈ D.W s n t) : x ∈ D.W s (n+1) (i::t) := by
  apply (D.cons_iff _ _ _ _ _).mpr
  refine ⟨D.L i (n+1) x,?_⟩
  rw [← eq_sub_of_add_eq (D.split i n x)]
  exact D.L_mem s n i t hi hx

theorem regular (b : Based.{max u v,w,0} E) (s : Finset J) (i : J) (hi : i ∉ s)
    (t : List J) (ht : t.Nodup) :
    ∀ n (x : E.X n), (X i : R A J) • x ∈ D.W s n t → x ∈ D.W s n t := by
  induction t with
  | nil =>
    intro n x hx
    apply cut_regular (b.basis n) s 0 hi x
    rw [zero_add,pow_one]
    exact hx
  | cons j t ih =>
    obtain ⟨hj,ht⟩ := List.nodup_cons.mp ht
    intro n
    rw [show n=n-1+1 by omega]
    intro x hx
    apply D.strip s (n-1) j t hj
    apply ih ht
    obtain ⟨y,hy⟩ := (D.cons_iff _ _ _ _ _).mp hx
    have hh := D.H_mem s (n-1) j t hy
    rwa [map_sub,map_smul,D.nil,sub_zero] at hh

#print axioms strip
#print axioms regular
end Data
end
end HigherReconstruction.DiagonalCreation
