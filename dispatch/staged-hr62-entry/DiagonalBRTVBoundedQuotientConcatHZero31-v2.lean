import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatWordLeibniz31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatAssocWord31
import HigherReconstruction.DiagonalBRTVBoundedQuotientWordD31Square
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Degree-zero cycles and boundaries of the actual finite-support word
complex, and its actual composition on the quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C D : BoundedCoh R}

private theorem wordHZero00Eq31 : (0:ℤ)+0 = 0 := by decide
private theorem wordHZeroInEq31 : (-1:ℤ)+1 = 0 := by decide
private theorem wordHZeroLeftPrimitiveEq31 : (0:ℤ)+(-1) = -1 := by decide
private theorem wordHZeroRightPrimitiveEq31 : (-1:ℤ)+0 = -1 := by decide

private def wordHTransport31 {p q : ℤ} (e : p = q) :
    (Word k K A B p : Type (u+1)) →ₗ[k] (Word k K A B q : Type (u+1)) := by
  subst q
  exact LinearMap.id

private theorem wordHTransport_cast31 {p q : ℤ} (e : p = q) (x : Word k K A B p) :
    wordHTransport31 k K e x = cast (congrArg (Word k K A B) e) x := by
  cases e
  rfl

private theorem wordHTransport_trans31 {p q r : ℤ} (e : p = q) (e' : q = r) (x : Word k K A B p) :
    wordHTransport31 k K e' (wordHTransport31 k K e x) = wordHTransport31 k K (e.trans e') x := by
  cases e
  cases e'
  rfl

private theorem wordHDTransport31 {p q : ℤ} (e : p = q) (x : Word k K A B p) :
    wordD31 k K (A:=A) (B:=B) q (wordHTransport31 k K e x) =
      wordHTransport31 k K (congrArg (fun d : ℤ => d+1) e) (wordD31 k K p x) := by
  cases e
  rfl

private theorem wordHConcatTransportLeft31 {p q q' : ℤ} (e : q = q')
    (y : Word k K B C q) (x : Word k K A B p) :
    concatWord31 k K p q' (wordHTransport31 k K e y) x =
      wordHTransport31 k K (congrArg (fun d : ℤ => p+d) e) (concatWord31 k K p q y x) := by
  cases e
  rfl

private theorem wordHConcatTransportRight31 {p p' q : ℤ} (e : p = p')
    (y : Word k K B C q) (x : Word k K A B p) :
    concatWord31 k K p' q y (wordHTransport31 k K e x) =
      wordHTransport31 k K (congrArg (fun d : ℤ => d+q) e) (concatWord31 k K p q y x) := by
  cases e
  rfl

def wordCycles0_31 (A B : BoundedCoh R) : Submodule k (Word k K A B 0) :=
  LinearMap.ker (wordD31 k K (A:=A) (B:=B) 0)

def wordBoundaryRaw0_31 (A B : BoundedCoh R) : Word k K A B (-1) →ₗ[k] Word k K A B 0 :=
  (wordHTransport31 k K (A:=A) (B:=B) wordHZeroInEq31).comp (wordD31 k K (A:=A) (B:=B) (-1))

private theorem wordBoundaryRawClosed0_31 (x : Word k K A B (-1)) :
    wordD31 k K (A:=A) (B:=B) 0 (wordBoundaryRaw0_31 k K A B x) = 0 := by
  change wordD31 k K (A:=A) (B:=B) 0
    (wordHTransport31 k K wordHZeroInEq31 (wordD31 k K (A:=A) (B:=B) (-1) x)) = 0
  rw [wordHDTransport31]
  have hs := LinearMap.congr_fun (wordD31_square k K (A:=A) (B:=B) (-1)) x
  change wordD31 k K (A:=A) (B:=B) ((-1:ℤ)+1) (wordD31 k K (A:=A) (B:=B) (-1) x) = 0 at hs
  rw [hs, map_zero]

def wordBoundaryInCycles0_31 (A B : BoundedCoh R) :
    Word k K A B (-1) →ₗ[k] (wordCycles0_31 k K A B : Type (u+1)) :=
  LinearMap.codRestrict (wordCycles0_31 k K A B) (wordBoundaryRaw0_31 k K A B)
    (fun x => LinearMap.mem_ker.mpr (wordBoundaryRawClosed0_31 k K x))

def wordBoundaries0_31 (A B : BoundedCoh R) : Submodule k (wordCycles0_31 k K A B) :=
  LinearMap.range (wordBoundaryInCycles0_31 k K A B)

abbrev WordHZero31 (A B : BoundedCoh R) := (wordCycles0_31 k K A B) ⧸ wordBoundaries0_31 k K A B

def wordHZeroClass31 (A B : BoundedCoh R) : wordCycles0_31 k K A B →ₗ[k] WordHZero31 k K A B :=
  (wordBoundaries0_31 k K A B).mkQ

def wordComp0_31 (A B C : BoundedCoh R) :
    Word k K B C 0 →ₗ[k] Word k K A B 0 →ₗ[k] Word k K A C 0 :=
  (concatWord31 k K (A:=A) (B:=B) (C:=C) 0 0).compr₂ (wordHTransport31 k K wordHZero00Eq31)

theorem wordComp0_31_closed (y : Word k K B C 0) (x : Word k K A B 0)
    (hy : wordD31 k K (A:=B) (B:=C) 0 y = 0) (hx : wordD31 k K (A:=A) (B:=B) 0 x = 0) :
    wordD31 k K (A:=A) (B:=C) 0 (wordComp0_31 k K A B C y x) = 0 := by
  change wordD31 k K (A:=A) (B:=C) 0 (wordHTransport31 k K wordHZero00Eq31
    (concatWord31 k K (A:=A) (B:=B) (C:=C) 0 0 y x)) = 0
  rw [wordHDTransport31, concatWord31_leibniz k K (A:=A) (B:=B) (C:=C) 0 0 y x, hy, hx]
  rw [← wordHTransport_cast31 k K (A:=A) (B:=C) (concatInternalLeftDegree31 0 0),
    ← wordHTransport_cast31 k K (A:=A) (B:=C) (concatInternalRightDegree31 0 0)]
  simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]

private theorem wordComp0_boundaryLeft31 (v : Word k K B C (-1)) (x : Word k K A B 0)
    (hx : wordD31 k K (A:=A) (B:=B) 0 x = 0) :
    wordComp0_31 k K A B C (wordBoundaryRaw0_31 k K B C v) x =
      wordBoundaryRaw0_31 k K A C (wordHTransport31 k K wordHZeroLeftPrimitiveEq31
        (concatWord31 k K (A:=A) (B:=B) (C:=C) 0 (-1) v x)) := by
  change wordHTransport31 k K (A:=A) (B:=C) wordHZero00Eq31
    (concatWord31 k K (A:=A) (B:=B) (C:=C) 0 0
      (wordHTransport31 k K wordHZeroInEq31 (wordD31 k K (A:=B) (B:=C) (-1) v)) x) =
    wordHTransport31 k K wordHZeroInEq31 (wordD31 k K (A:=A) (B:=C) (-1)
      (wordHTransport31 k K wordHZeroLeftPrimitiveEq31 (concatWord31 k K (A:=A) (B:=B) (C:=C) 0 (-1) v x)))
  rw [wordHConcatTransportLeft31, wordHDTransport31, concatWord31_leibniz k K (A:=A) (B:=B) (C:=C) 0 (-1) v x, hx]
  rw [← wordHTransport_cast31 k K (A:=A) (B:=C) (concatInternalLeftDegree31 0 (-1)),
    ← wordHTransport_cast31 k K (A:=A) (B:=C) (concatInternalRightDegree31 0 (-1))]
  simp only [map_zero, smul_zero, add_zero, wordHTransport_trans31]

private theorem wordComp0_boundaryRight31 (y : Word k K B C 0) (v : Word k K A B (-1))
    (hy : wordD31 k K (A:=B) (B:=C) 0 y = 0) :
    wordComp0_31 k K A B C y (wordBoundaryRaw0_31 k K A B v) =
      wordBoundaryRaw0_31 k K A C (wordHTransport31 k K wordHZeroRightPrimitiveEq31
        (concatWord31 k K (A:=A) (B:=B) (C:=C) (-1) 0 y v)) := by
  change wordHTransport31 k K (A:=A) (B:=C) wordHZero00Eq31
    (concatWord31 k K (A:=A) (B:=B) (C:=C) 0 0 y
      (wordHTransport31 k K wordHZeroInEq31 (wordD31 k K (A:=A) (B:=B) (-1) v))) =
    wordHTransport31 k K wordHZeroInEq31 (wordD31 k K (A:=A) (B:=C) (-1)
      (wordHTransport31 k K wordHZeroRightPrimitiveEq31 (concatWord31 k K (A:=A) (B:=B) (C:=C) (-1) 0 y v)))
  rw [wordHConcatTransportRight31, wordHDTransport31, concatWord31_leibniz k K (A:=A) (B:=B) (C:=C) (-1) 0 y v, hy]
  rw [← wordHTransport_cast31 k K (A:=A) (B:=C) (concatInternalLeftDegree31 (-1) 0),
    ← wordHTransport_cast31 k K (A:=A) (B:=C) (concatInternalRightDegree31 (-1) 0)]
  have hs : degreeSign k (0:ℤ) = 1 := by simp [degreeSign]
  simp only [map_zero, LinearMap.zero_apply, zero_add, hs, one_smul, wordHTransport_trans31]

private def wordCycleCompAt31 (A B C : BoundedCoh R) (y : wordCycles0_31 k K B C) :
    wordCycles0_31 k K A B →ₗ[k] wordCycles0_31 k K A C :=
  LinearMap.codRestrict (wordCycles0_31 k K A C)
    ((wordComp0_31 k K A B C y.val).comp (wordCycles0_31 k K A B).subtype)
    (fun x => LinearMap.mem_ker.mpr
      (wordComp0_31_closed k K y.val x.val (LinearMap.mem_ker.mp y.property) (LinearMap.mem_ker.mp x.property)))

def wordCycleComp0_31 (A B C : BoundedCoh R) :
    wordCycles0_31 k K B C →ₗ[k] wordCycles0_31 k K A B →ₗ[k] wordCycles0_31 k K A C where
  toFun := wordCycleCompAt31 k K A B C
  map_add' y z := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change wordComp0_31 k K A B C (y.val+z.val) x.val =
      wordComp0_31 k K A B C y.val x.val + wordComp0_31 k K A B C z.val x.val
    rw [map_add, LinearMap.add_apply]
  map_smul' a y := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change wordComp0_31 k K A B C (a • y.val) x.val = a • wordComp0_31 k K A B C y.val x.val
    rw [map_smul, LinearMap.smul_apply]

theorem wordCycleComp0_boundary_left31 (y : wordCycles0_31 k K B C) (x : wordCycles0_31 k K A B)
    (hy : y ∈ wordBoundaries0_31 k K B C) :
    wordCycleComp0_31 k K A B C y x ∈ wordBoundaries0_31 k K A C := by
  obtain ⟨v,rfl⟩ := hy
  refine ⟨wordHTransport31 k K wordHZeroLeftPrimitiveEq31 (concatWord31 k K (A:=A) (B:=B) (C:=C) 0 (-1) v x.val), ?_⟩
  apply Subtype.ext
  exact (wordComp0_boundaryLeft31 k K v x.val (LinearMap.mem_ker.mp x.property)).symm

theorem wordCycleComp0_boundary_right31 (y : wordCycles0_31 k K B C) (x : wordCycles0_31 k K A B)
    (hx : x ∈ wordBoundaries0_31 k K A B) :
    wordCycleComp0_31 k K A B C y x ∈ wordBoundaries0_31 k K A C := by
  obtain ⟨v,rfl⟩ := hx
  refine ⟨wordHTransport31 k K wordHZeroRightPrimitiveEq31 (concatWord31 k K (A:=A) (B:=B) (C:=C) (-1) 0 y.val v), ?_⟩
  apply Subtype.ext
  exact (wordComp0_boundaryRight31 k K y.val v (LinearMap.mem_ker.mp y.property)).symm

private def wordHZeroCompAt31 (A B C : BoundedCoh R) (y : wordCycles0_31 k K B C) :
    WordHZero31 k K A B →ₗ[k] WordHZero31 k K A C :=
  (wordBoundaries0_31 k K A B).liftQ (R₂:=k) (M₂:=WordHZero31 k K A C) (τ₁₂:=RingHom.id k)
    ((wordHZeroClass31 k K A C).comp (wordCycleComp0_31 k K A B C y))
    (fun x hx => LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero (wordBoundaries0_31 k K A C)).mpr
      (wordCycleComp0_boundary_right31 k K y x hx)))

private def wordHZeroCompFromCycles31 (A B C : BoundedCoh R) :
    wordCycles0_31 k K B C →ₗ[k] WordHZero31 k K A B →ₗ[k] WordHZero31 k K A C where
  toFun := wordHZeroCompAt31 k K A B C
  map_add' y z := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (wordBoundaries0_31 k K A B).mkQ_surjective x
    change wordHZeroClass31 k K A C (wordCycleComp0_31 k K A B C (y+z) v) =
      wordHZeroClass31 k K A C (wordCycleComp0_31 k K A B C y v) +
        wordHZeroClass31 k K A C (wordCycleComp0_31 k K A B C z v)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' a y := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (wordBoundaries0_31 k K A B).mkQ_surjective x
    change wordHZeroClass31 k K A C (wordCycleComp0_31 k K A B C (a • y) v) =
      a • wordHZeroClass31 k K A C (wordCycleComp0_31 k K A B C y v)
    rw [map_smul, LinearMap.smul_apply, map_smul]

def wordHZeroComp31 (A B C : BoundedCoh R) :
    WordHZero31 k K B C →ₗ[k] WordHZero31 k K A B →ₗ[k] WordHZero31 k K A C :=
  (wordBoundaries0_31 k K B C).liftQ (R₂:=k) (M₂:=WordHZero31 k K A B →ₗ[k] WordHZero31 k K A C)
    (τ₁₂:=RingHom.id k) (wordHZeroCompFromCycles31 k K A B C) (by
      intro y hy
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro x
      obtain ⟨v,rfl⟩ := (wordBoundaries0_31 k K A B).mkQ_surjective x
      change wordHZeroClass31 k K A C (wordCycleComp0_31 k K A B C y v) = 0
      exact (Submodule.Quotient.mk_eq_zero (wordBoundaries0_31 k K A C)).mpr
        (wordCycleComp0_boundary_left31 k K y v hy))

theorem wordHZeroComp31_class (y : wordCycles0_31 k K B C) (x : wordCycles0_31 k K A B) :
    wordHZeroComp31 k K A B C (wordHZeroClass31 k K B C y) (wordHZeroClass31 k K A B x) =
      wordHZeroClass31 k K A C (wordCycleComp0_31 k K A B C y x) := rfl

theorem wordHZeroComp31_assoc (z : WordHZero31 k K C D) (y : WordHZero31 k K B C) (x : WordHZero31 k K A B) :
    wordHZeroComp31 k K A B D (wordHZeroComp31 k K B C D z y) x =
      wordHZeroComp31 k K A C D z (wordHZeroComp31 k K A B C y x) := by
  obtain ⟨z,rfl⟩ := (wordBoundaries0_31 k K C D).mkQ_surjective z
  obtain ⟨y,rfl⟩ := (wordBoundaries0_31 k K B C).mkQ_surjective y
  obtain ⟨x,rfl⟩ := (wordBoundaries0_31 k K A B).mkQ_surjective x
  change wordHZeroComp31 k K A B D (wordHZeroComp31 k K B C D (wordHZeroClass31 k K C D z)
      (wordHZeroClass31 k K B C y)) (wordHZeroClass31 k K A B x) =
    wordHZeroComp31 k K A C D (wordHZeroClass31 k K C D z)
      (wordHZeroComp31 k K A B C (wordHZeroClass31 k K B C y) (wordHZeroClass31 k K A B x))
  simp only [wordHZeroComp31_class]
  apply congrArg (wordHZeroClass31 k K A D)
  apply Subtype.ext
  exact concatWord31_assoc k K (A:=A) (B:=B) (C:=C) (D:=D) 0 0 0 z.val y.val x.val

def wordZeroCycle31 (f : Homogeneous A B 0) (hf : delta 0 f = 0) : wordCycles0_31 k K A B := by
  refine ⟨zeroWord k K f, LinearMap.mem_ker.mpr ?_⟩
  change wordD31 k K (A:=A) (B:=B) 0 (wordIn k K 0 0 (ULift.up f)) = 0
  rw [wordD31_wordIn_zero k K (A:=A) (B:=B) 0 (ULift.up f)]
  have h : internalN k K A 0 B 0 (ULift.up f) = 0 := by
    change (ULift.up (delta 0 f) : block k K A 0 B ((0:ℤ)+1)) = 0
    rw [hf]
    rfl
  rw [h, map_zero]

theorem wordComp0_31_zeroWord (g : Homogeneous B C 0) (f : Homogeneous A B 0) :
    wordComp0_31 k K A B C (zeroWord k K g) (zeroWord k K f) =
      zeroWord k K (compose g f : Homogeneous A C 0) := by
  change wordHTransport31 k K wordHZero00Eq31
    (concatWord31 k K (A:=A) (B:=B) (C:=C) 0 0 (wordIn k K 0 0 (ULift.up g)) (wordIn k K 0 0 (ULift.up f))) = _
  rw [concatWord31_wordIn_wordIn k K (A:=A) (B:=B) (C:=C) 0 0 0 0 (ULift.up g) (ULift.up f),
    concatBlock31_zero k K (A:=A) (B:=B) (C:=C) 0 0 0 g (ULift.up f), postBlock31_zero_pure]
  rfl

open SYStalk.StalkBounded in
def wordHZeroOrdinary31 {M N : Coh R} (f : M.M →ₗ[R] N.M) :
    WordHZero31 k K (object M) (object N) :=
  wordHZeroClass31 k K (object M) (object N) (wordZeroCycle31 k K (ordinary f).val (ordinary f).property)

open SYStalk.StalkBounded in
theorem wordHZeroOrdinary31_comp {M N T : Coh R} (f : M.M →ₗ[R] N.M) (g : N.M →ₗ[R] T.M) :
    wordHZeroComp31 k K (object M) (object N) (object T)
      (wordHZeroOrdinary31 k K g) (wordHZeroOrdinary31 k K f) =
    wordHZeroOrdinary31 k K (g.comp f) := by
  unfold wordHZeroOrdinary31
  rw [wordHZeroComp31_class]
  apply congrArg (wordHZeroClass31 k K (object M) (object T))
  apply Subtype.ext
  exact (wordComp0_31_zeroWord k K (ordinary g).val (ordinary f).val).trans
    (ordinary_zeroWord_comp k K f g).symm

section Selected
open SYStalk.StalkBounded
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
variable {I : Type u} [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}

/-- The class of the same selected ordinary map, in the native finite Word H⁰.
This declaration makes no comparison to Hochschild or to another model. -/
def selectedWordHZero31 (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (hb : Splits F b) : WordHZero31 k K (object (s.cokernel (point hb))) (object (Coh.residue R)) :=
  wordHZeroOrdinary31 k K (s.comparison h hb)
end Selected

#print axioms wordBoundaryInCycles0_31
#print axioms wordComp0_31_closed
#print axioms wordCycleComp0_boundary_left31
#print axioms wordCycleComp0_boundary_right31
#print axioms wordHZeroComp31
#print axioms wordHZeroComp31_class
#print axioms wordHZeroComp31_assoc
#print axioms wordHZeroOrdinary31_comp
#print axioms selectedWordHZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
