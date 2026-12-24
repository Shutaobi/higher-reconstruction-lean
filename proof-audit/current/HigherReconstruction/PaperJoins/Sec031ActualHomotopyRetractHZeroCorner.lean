import HigherReconstruction.DiagonalMoritaCompose
import HigherReconstruction.DiagonalPointHZeroMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The actual degree-zero sandwich of a fixed pair of homotopy-retract
arrows is k-linear, multiplicative, and injective. Its unit is the actual
primitive idempotent in the same full endomorphism algebra. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalDGA DiagonalClasses
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)
  {U V W Z : S}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

private theorem e0 : (0:ℤ)+0=0 := rfl

def postZero31 (x : L.Hom V W 0) : L.Hom U V 0 →ₗ[k] L.Hom U W 0 where
  toFun y := L.comp e0 x y
  map_add' y z := by
    obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
    obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
    obtain ⟨z,rfl⟩ := (exacts _ _).mkQ_surjective z
    rw [← map_add,L.comp_cls,L.comp_cls,L.comp_cls,← map_add]
    exact congrArg (cls (L.hom U W) 0) (Subtype.ext (map_add (L.m e0 x.val) y.val z.val))
  map_smul' a y := by
    obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
    obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
    rw [← map_smul,L.comp_cls,L.comp_cls,← map_smul]
    exact congrArg (cls (L.hom U W) 0) (Subtype.ext (map_smul (L.m e0 x.val) a y.val))

def preZero31 (y : L.Hom U V 0) : L.Hom V W 0 →ₗ[k] L.Hom U W 0 where
  toFun x := L.comp e0 x y
  map_add' x z := by
    obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
    obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
    obtain ⟨z,rfl⟩ := (exacts _ _).mkQ_surjective z
    rw [← map_add,L.comp_cls,L.comp_cls,L.comp_cls,← map_add]
    exact congrArg (cls (L.hom U W) 0) (Subtype.ext
      (DFunLike.congr_fun (map_add (L.m e0) x.val z.val) y.val))
  map_smul' a x := by
    obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
    obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
    rw [← map_smul,L.comp_cls,L.comp_cls,← map_smul]
    exact congrArg (cls (L.hom U W) 0) (Subtype.ext
      (DFunLike.congr_fun (map_smul (L.m e0) a x.val) y.val))

theorem reassocZero31 (a : L.Hom W Z 0) (b : L.Hom V W 0) (c : L.Hom U V 0) :
    L.comp e0 (L.comp e0 a b) c = L.comp e0 a (L.comp e0 b c) := by
  obtain ⟨a,rfl⟩ := (exacts _ _).mkQ_surjective a
  obtain ⟨b,rfl⟩ := (exacts _ _).mkQ_surjective b
  obtain ⟨c,rfl⟩ := (exacts _ _).mkQ_surjective c
  rw [L.comp_cls,L.comp_cls,L.comp_cls,L.comp_cls]
  exact congrArg (cls (L.hom U Z) 0) (Subtype.ext (L.assoc e0 e0 a.val b.val c.val))

theorem unitLeftZero31 (a : L.Hom U V 0) : L.comp e0 (L.ident V) a = a := by
  obtain ⟨a,rfl⟩ := (exacts _ _).mkQ_surjective a
  rw [Table.ident,L.comp_cls]
  exact congrArg (cls (L.hom U V) 0) (Subtype.ext (L.unit a.val).1)

theorem unitRightZero31 (a : L.Hom U V 0) : L.comp e0 a (L.ident U) = a := by
  obtain ⟨a,rfl⟩ := (exacts _ _).mkQ_surjective a
  rw [Table.ident,L.comp_cls]
  exact congrArg (cls (L.hom U V) 0) (Subtype.ext (L.unit a.val).2)

theorem endZeroMul31 (U : S) (a b : H0 (L.atLabel U)) :
    (show L.Hom U U 0 from a*b) = L.comp e0 a b := by
  obtain ⟨a,rfl⟩ := H0.onto (L.atLabel U) a
  obtain ⟨b,rfl⟩ := H0.onto (L.atLabel U) b
  rw [H0.product]
  exact (L.comp_cls e0 a b).symm

def spreadZero31 (x : L.Hom U V 0) (y : L.Hom V U 0) :
    H0 (L.atLabel U) →ₗ[k] H0 (L.atLabel V) :=
  (L.postZero31 x).comp (L.preZero31 y)

@[simp] theorem spreadZero_apply31 (x : L.Hom U V 0) (y : L.Hom V U 0)
    (a : H0 (L.atLabel U)) :
    L.spreadZero31 x y a = L.comp e0 x (L.comp e0 a y) := rfl

theorem spreadZero_leftInverse31 (x : L.Hom U V 0) (y : L.Hom V U 0)
    (h : L.comp e0 y x = L.ident U) :
    Function.LeftInverse (L.spreadZero31 y x) (L.spreadZero31 x y) := by
  intro a
  simp only [L.spreadZero_apply31]
  rw [L.reassocZero31 x (L.comp e0 a y) x,
    ← L.reassocZero31 y x (L.comp e0 (L.comp e0 a y) x),
    h,L.unitLeftZero31,L.reassocZero31 a y x,h,L.unitRightZero31]

theorem spreadZero_one31 (x : L.Hom U V 0) (y : L.Hom V U 0) :
    L.spreadZero31 x y (1 : H0 (L.atLabel U)) = L.comp e0 x y := by
  change L.comp e0 x (L.comp e0 (L.ident U) y) = _
  rw [L.unitLeftZero31]

theorem spreadZero_mul31 (x : L.Hom U V 0) (y : L.Hom V U 0)
    (h : L.comp e0 y x = L.ident U) (a b : H0 (L.atLabel U)) :
    L.spreadZero31 x y (a*b) = L.spreadZero31 x y a * L.spreadZero31 x y b := by
  simp only [L.endZeroMul31,L.spreadZero_apply31]
  rw [L.reassocZero31 a b y,
    L.reassocZero31 x (L.comp e0 a y) (L.comp e0 x (L.comp e0 b y)),
    L.reassocZero31 a y (L.comp e0 x (L.comp e0 b y)),
    ← L.reassocZero31 y x (L.comp e0 b y),
    h,L.unitLeftZero31]

/-- The finite-dimensionality of a homotopy retract is inherited via the
same actual sandwich, not from an asserted equality with an arbitrary
abstract corner. -/
theorem actualHomotopyRetractHZeroFinite31 [FiniteDimensional k (H0 (L.atLabel V))]
    (r : L.Split U V) : FiniteDimensional k (H0 (L.atLabel U)) := by
  obtain ⟨x,y,h⟩ := r
  exact FiniteDimensional.of_injective (L.spreadZero31 x y)
    (L.spreadZero_leftInverse31 x y h).injective

/-- This sub-idempotent condition is the literal primitive nonzero
idempotent of the actual H^0 ring; it does not assert locality. -/
def PrimitiveIdempotent31 {R : Type*} [Ring R] (e : R) : Prop :=
  e ≠ 0 ∧ e*e=e ∧ ∀ f : R, f*f=f → e*f=f → f*e=f → f=0 ∨ f=e

/-- The same retract realizes the unit as the given primitive projection,
so H^0 of this object has no nontrivial idempotents. This is the exact
input needed for the standard finite-algebra Krull--Schmidt fact. -/
theorem actualPrimitiveRetractTrivialIdempotents31
    (x : L.Hom U V 0) (y : L.Hom V U 0)
    (h : L.comp e0 y x = L.ident U)
    (hp : PrimitiveIdempotent31 (show H0 (L.atLabel V) from L.comp e0 x y)) :
    (0 : H0 (L.atLabel U)) ≠ 1 ∧
    ∀ a : H0 (L.atLabel U), a*a=a → a=0 ∨ a=1 := by
  let f := L.spreadZero31 x y
  have hf := (L.spreadZero_leftInverse31 x y h).injective
  have h1 := L.spreadZero_one31 x y
  have hm := L.spreadZero_mul31 x y h
  refine ⟨?_,?_⟩
  · intro he
    apply hp.1
    -- The direct equality at the unit in the actual spread map.
    exact h1.symm.trans ((congrArg f he.symm).trans (map_zero f))
  · intro a ha
    have q : f a * f a = f a := (hm a a).symm.trans (congrArg f ha)
    have l : (show H0 (L.atLabel V) from L.comp e0 x y) * f a = f a := by
      rw [← h1,← hm,one_mul]
    have r : f a * (show H0 (L.atLabel V) from L.comp e0 x y) = f a := by
      rw [← h1,← hm,mul_one]
    rcases hp.2.2 (f a) q l r with hq|hq
    · exact .inl (hf (hq.trans (map_zero f).symm))
    · exact .inr (hf (hq.trans h1.symm))

#print axioms spreadZero_leftInverse31
#print axioms spreadZero_mul31
#print axioms actualHomotopyRetractHZeroFinite31
#print axioms actualPrimitiveRetractTrivialIdempotents31
end HigherReconstruction.PointRecovery.Morita.Table
end
