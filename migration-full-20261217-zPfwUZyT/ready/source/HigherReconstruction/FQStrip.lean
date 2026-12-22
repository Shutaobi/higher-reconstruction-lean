import HigherReconstruction.FPMap
import HigherReconstruction.D5GeoPathSplit

/-!
# The leading edge of a series is a genuine linear projection
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}



open CompletedPathProduct (sumCuts)

theorem strip_coeff (a : Edge) (x : Paths R) (i : V) (s : List Edge) :
    coeff (R:=R) i s (lstrip a x) =
    if i = src (rev a) then coeff (R:=R) (src a) (a::s) x else 0 := rfl

def strip (a : Edge) : Paths R →ₗ[R] Paths R where
  toFun := lstrip a
  map_add' x y := by
    apply ext
    intro i s
    rw [strip_coeff,map_add,map_add,strip_coeff,strip_coeff]
    split <;> simp
  map_smul' r x := by
    apply ext
    intro i s
    rw [RingHom.id_apply,strip_coeff,map_smul,map_smul,strip_coeff]
    split <;> simp

theorem strip_vertex (a : Edge) (i : V) :
    strip (R:=R) a (e i : Paths R) = 0 := by
  apply ext
  intro v s
  change coeff (R:=R) v s (lstrip a (e i)) = _
  simp [strip_coeff,coeff_e]

theorem strip_left (a : Edge) (i : V) (x : Paths R) :
    strip (R:=R) a (e i * x) = if i = src a then strip (R:=R) a x else 0 := by
  change lstrip a (e i * x) = if i = src a then lstrip a x else 0
  apply ext
  intro v s
  rw [strip_coeff,left]
  by_cases h : i = src a
  · subst i; rw [if_pos rfl,if_pos rfl,strip_coeff]
  · rw [if_neg h,if_neg (Ne.symm h),map_zero];simp

theorem strip_edge (a h : Edge) (x : Paths R) :
    strip (R:=R) a (arrow h * x) = if a=h then e (src (rev h)) * x else 0 := by
  change lstrip a (arrow h * x) = _
  apply ext
  intro v s
  rw [strip_coeff,prepend]
  by_cases ha : a = h
  · subst h
    rw [if_pos rfl,left,if_pos (show src a = src a ∧ a = a from ⟨rfl,rfl⟩)]
    split
    · next hv => rw [hv]
    · rfl
  · simp [ha]

theorem coeff_prepend_nil (a : Edge) (x : Paths R) (i : V) :
    coeff (R:=R) i [] (arrow a*x) = 0 := by
  simp [coeff_mul,sumCuts,coeff_arrow]

#print axioms strip_edge
#print axioms strip_left
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

