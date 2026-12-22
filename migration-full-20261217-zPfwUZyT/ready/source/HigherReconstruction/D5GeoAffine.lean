import HigherReconstruction.D5GeoAlignment
import HigherReconstruction.D5GeoRegularPair
import HigherReconstruction.D5OrdinaryAdic

/-!
# The affine surface over the formal disk and its map to the germ

The coefficient ring is already K[[t]]. Only the three surface variables
are polynomial. The four-variable polynomial ring supplies jet representatives.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Affine
open GenericDoubleRoot Weyl Singular
variable {K : Type*} [Field K]

inductive Coord where
  | x | y | z
  deriving DecidableEq

instance : Fintype Coord := ⟨{.x,.y,.z},by intro j; cases j <;> simp⟩

abbrev Poly (K : Type*) [Field K] := MvPolynomial Coord (Base K)
abbrev Four (K : Type*) [Field K] := MvPolynomial V K

def var : Coord → V
  | .x => .x
  | .y => .y
  | .z => .z

open MvPolynomial (X C)

def coord : V → Poly K
  | .t => C PowerSeries.X
  | .x => X .x
  | .y => X .y
  | .z => X .z

theorem from_var (i : Coord) : coord (K:=K) (var i) = X i := by cases i <;> rfl

def origin (K : Type*) [Field K] : Ideal (Poly K) := Ideal.span (Set.range coord)

theorem coord_mem (i : V) : coord i ∈ origin K := Ideal.subset_span ⟨i,rfl⟩

def embed : Poly K →+* S K := MvPolynomial.eval₂Hom axisHom (MvPowerSeries.X ∘ var)
def incl : Four K →+* Poly K := MvPolynomial.eval₂Hom (C.comp PowerSeries.C) coord
def liftPoly : Four K →+* S K := MvPolynomial.coeToMvPowerSeries.ringHom

theorem embed_C (u : Base K) : embed (C u) = axisHom u := MvPolynomial.eval₂Hom_C _ _ _
theorem embed_X (i : Coord) : embed (K:=K) (X i) = MvPowerSeries.X (var i) :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem embed_coord (j : V) : embed (K:=K) (coord j) = MvPowerSeries.X j := by
  cases j
  · rw [coord,embed_C];exact Section.axis_X
  all_goals rw [coord,embed_X];rfl

theorem incl_C (u : K) : incl (C u) = C (PowerSeries.C u) := MvPolynomial.eval₂Hom_C _ _ _
theorem incl_X (j : V) : incl (K:=K) (X j) = coord j := MvPolynomial.eval₂Hom_X' _ _ _
theorem lift_C (u : K) : liftPoly (C u) = MvPowerSeries.C u := MvPolynomial.coe_C _
theorem lift_X (j : V) : liftPoly (K:=K) (X j) = MvPowerSeries.X j := MvPolynomial.coe_X _

theorem embed_incl (p : Four K) : embed (incl p) = liftPoly p := by
  have h : (embed (K:=K)).comp incl = liftPoly := by
    apply MvPolynomial.ringHom_ext
    · intro a; rw [RingHom.comp_apply,incl_C,embed_C,lift_C]; exact Section.axis_C a
    · intro i; rw [RingHom.comp_apply,incl_X,embed_coord,lift_X]
  exact RingHom.congr_fun h p

def relation (c : K) : Poly K := familyH (C ∘ diskArc c) (X .x) (X .y) (X .z)

theorem embed_relation [CharZero K] (c : K) : embed (relation c) = H_c c := by
  have h : embed ∘ C ∘ diskArc c = surfaceArc c := by
    rw [← on_axis];funext i; exact embed_C _
  rw [relation,map_H,h,embed_X,embed_X,embed_X]
  exact surface_H c

abbrev equation (c : K) := Ideal.span ({relation c} : Set (Poly K))
abbrev Surface (c : K) := Poly K ⧸ equation c
def closed (c : K) : Ideal (Surface c) := (origin K).map (Ideal.Quotient.mk (equation c))
def maximal (c : K) : Ideal (Local.BaseRing c) :=
  (ordinary K).map (Ideal.Quotient.mk (Local.equation c))

end Affine

end HigherReconstruction.D5Contact.Formal.Geometry
