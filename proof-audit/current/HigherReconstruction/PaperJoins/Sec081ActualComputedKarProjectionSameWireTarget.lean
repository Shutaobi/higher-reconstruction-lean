import HigherReconstruction.PaperJoins.Sec081ActualMarkedKarProjectionFromLinearLift
import HigherReconstruction.PaperJoins.Sec081ActualRawSignedWireTargetInverse
import HigherReconstruction.PaperJoins.Sec081KMActualConcretePrintedGraphSource81

/-! The finite KLM/Schwarz normalization is used on the actual printed
KM source and on the exact literal wire target at the same time.
The only independent input is the genuine linear comparison of the
two raw marked Cartan base reads. The computed signed permutation,
inverse pullback of the source projection, and target coordinate
equivalence are not separately supplied. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase HROriginalWireBase
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMFiveRootPolynomial
open KMActualCartan81 KarMarkedSourceIso81
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

/-- The raw named KLM/Schwarz lift on the actual geometric source
is a genuine native linear automorphism of the five-coordinate Cartan
space, normalizing the actual Weyl group, with its exact coefficient
reads. The previous internal D5GeoNormalizer theorem constructs the
scale and signed permutation. Neither its signed witness nor any
normalized source comparison is a field. -/
structure NativeActualPrintedKMLinearComparison81 where
  raw : (actualKMPrintedOverWire ℂ).carrier ⟶
    Spec (CommRingCat.of (ActualCBHAffineTraceBase ℂ))
  lift : Weyl.GL ℂ
  normalizes : Weyl.Normalizes lift
  ground : ∀ a, actualD5KarRawParameterRead81 (actualKMPrintedOverWire ℂ) raw (MvPolynomial.C a)=
    actualD5KarOriginalParameterRead81 (actualKMPrintedOverWire ℂ) (MvPolynomial.C a)
  linear : ∀ i,actualD5KarRawParameterRead81 (actualKMPrintedOverWire ℂ) raw (MvPolynomial.X i)=
    ∑ j,actualD5KarOriginalParameterRead81 (actualKMPrintedOverWire ℂ)
        (MvPolynomial.C (actualD5NativeLinearLiftMatrix81 lift i j))*
      actualD5KarOriginalParameterRead81 (actualKMPrintedOverWire ℂ) (MvPolynomial.X j)

namespace NativeActualPrintedKMLinearComparison81
variable (a : NativeActualPrintedKMLinearComparison81)

def L : Fin 5 → Fin 5 → ℂ := actualD5NativeLinearLiftMatrix81 a.lift

private theorem normalization :
    ∃ (c : ℂ),c≠0 ∧ ∃ (p : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ),
      (∀ j,e j=1 ∨ e j= -1) ∧
      (∀ i j,a.L i j=c*(if i=p j then (e j:ℂ) else 0)) ∧
      ∀ b : OriginalParameters ℂ,
        nativeActualContractionGammaHom
          (actualD5NormalizedNamedParameterProjection81 (actualKMPrintedOverWire ℂ) a.raw c p e)
          ((originalKMFullAffineMomentBaseAlgEquiv ℂ).symm b)=
        nativeActualContractionGammaHom (actualKMPrintedOverWire ℂ).wire (originalBToSurface ℂ b) :=
  actualD5NormalizeNamedKarProjectionFromLinearLift81
    (actualKMPrintedOverWire ℂ) a.raw a.lift a.normalizes a.ground a.linear

def c : ℂ := Classical.choose a.normalization

theorem hc : a.c≠0 := (Classical.choose_spec a.normalization).1

def marking :
    {m : Equiv.Perm (Fin 5) × (Fin 5 → ℤ) //
      (∀ j,m.2 j=1 ∨ m.2 j= -1) ∧
      (∀ i j,a.L i j=a.c*(if i=m.1 j then (m.2 j:ℂ) else 0)) ∧
      ∀ b : OriginalParameters ℂ,
        nativeActualContractionGammaHom
          (actualD5NormalizedNamedParameterProjection81 (actualKMPrintedOverWire ℂ) a.raw a.c m.1 m.2)
          ((originalKMFullAffineMomentBaseAlgEquiv ℂ).symm b)=
        nativeActualContractionGammaHom (actualKMPrintedOverWire ℂ).wire (originalBToSurface ℂ b)} :=
  let h := (Classical.choose_spec a.normalization).2
  let p := Classical.choose h
  let e := Classical.choose (Classical.choose_spec h)
  ⟨(p,e),Classical.choose_spec (Classical.choose_spec h)⟩

def normalized : (actualKMPrintedOverWire ℂ).carrier ⟶
    Spec (CommRingCat.of (ActualCBHAffineTraceBase ℂ)) :=
  actualD5NormalizedNamedParameterProjection81 (actualKMPrintedOverWire ℂ)
    a.raw a.c a.marking.val.1 a.marking.val.2

theorem normalizedReads (b : OriginalParameters ℂ) :
    nativeActualContractionGammaHom a.normalized ((originalKMFullAffineMomentBaseAlgEquiv ℂ).symm b)=
      nativeActualContractionGammaHom (actualKMPrintedOverWire ℂ).wire (originalBToSurface ℂ b) :=
  a.marking.property.2.2 b

/-- The row i of L uses the inverse of the computed column permutation.
This is the *same* signed permutation and scalar as normalized above. -/
def wireTarget : Surface ℂ ≃+* Surface ℂ :=
  actualD5WireTargetSignedNormalizationEquiv81 ℂ a.c Complex.I a.marking.val.1.symm
    (actualD5InverseWireSigns81 a.marking.val.1 a.marking.val.2)
    (fun i => a.marking.property.1 (a.marking.val.1.symm i)) a.hc
    (by rw [pow_two]; exact Complex.I_mul_I)

/-- The exact forward target map carries the five original base
coordinates by the *same matrix L*. Thus the coordinate equivalence on
the printed hypersurface is not an unrelated theorem used only as a
separate receipt. We do not infer an isomorphism of two chambers. -/
theorem wireTargetReadRawLinearBase (i : Fin 5) :
    a.wireTarget (originalBToSurface ℂ (MvPolynomial.X i)) =
      ∑ j,originalBToSurface ℂ (MvPolynomial.C (a.L i j))*
        originalBToSurface ℂ (MvPolynomial.X j) := by
  classical
  let p := a.marking.val.1
  let e := a.marking.val.2
  have hL : ∀ i j,a.L i j=a.c*(if i=p j then (e j:ℂ) else 0) := a.marking.property.2.1
  have hsum : (∑ j,originalBToSurface ℂ (MvPolynomial.C (a.L i j))*
      originalBToSurface ℂ (MvPolynomial.X j)) =
      originalBToSurface ℂ (MvPolynomial.C (a.c*(e (p.symm i):ℂ)))*
        originalBToSurface ℂ (MvPolynomial.X (p.symm i)) := by
    rw [Finset.sum_eq_single (p.symm i)]
    · rw [hL,p.apply_symm_apply,if_pos rfl]
    · intro j _ hj
      have hne : i≠ p j := fun h => hj (p.injective (h.symm.trans (p.apply_symm_apply i).symm))
      rw [hL,if_neg hne,mul_zero,map_zero,map_zero,zero_mul]
    · simp
  rw [originalSurface_b_reads,hsum]
  have hi : Complex.I^2=-1 := by rw [pow_two]; exact Complex.I_mul_I
  change actualD5SignedWireTargetMap81 ℂ a.c Complex.I p.symm
    (actualD5InverseWireSigns81 p e) (fun j => a.marking.property.1 (p.symm j)) a.hc hi
      (Ideal.Quotient.mk (EquationIdeal ℂ) (actualD5LiteralWireRoots81 ℂ i)) = _
  rw [actualD5SignedWireTargetMapOnRaw81,actualD5RawSignedWireRootRead81]
  change Ideal.Quotient.mk (EquationIdeal ℂ)
      (actualD5RawGround81 ℂ a.c * (e (p.symm i):Raw ℂ)*
        actualD5LiteralWireRoots81 ℂ (p.symm i)) = _
  rw [originalSurface_ground_reads, originalSurface_b_reads, map_mul,map_mul]
  have hmul : MvPolynomial.C (MvPolynomial.C (a.c*(e (p.symm i):ℂ))) =
      actualD5RawGround81 ℂ a.c * (e (p.symm i):Raw ℂ) := by
    simp [actualD5RawGround81,map_mul]
  rw [hmul,map_mul]
  all_goals rfl

/-- The actual target coordinate change fixes the literal base field,
not only the five nonconstant coordinate functions. -/
theorem wireTargetReadGround (k : ℂ) :
    a.wireTarget (originalBToSurface ℂ (MvPolynomial.C k)) =
      originalBToSurface ℂ (MvPolynomial.C k) := by
  let p := a.marking.val.1
  let e := a.marking.val.2
  have hi : Complex.I^2=-1 := by rw [pow_two]; exact Complex.I_mul_I
  rw [originalSurface_ground_reads]
  change actualD5SignedWireTargetMap81 ℂ a.c Complex.I p.symm
    (actualD5InverseWireSigns81 p e) (fun j => a.marking.property.1 (p.symm j)) a.hc hi
      (Ideal.Quotient.mk (EquationIdeal ℂ) (actualD5RawGround81 ℂ k))=_
  rw [actualD5SignedWireTargetMapOnRaw81,actualD5RawSignedWireGroundRead81]
  all_goals rfl

/-- Exact original raw source projection through the actual signed
wire target equivalence, on *all* Cartan polynomials. Thus the selected
source model's two coordinate reads commute; no independent same-source
isomorphism or unrelated base map has been added. -/
theorem rawProjectionViaWireTarget :
    actualD5KarRawParameterRead81 (actualKMPrintedOverWire ℂ) a.raw =
      (nativeActualContractionGammaHom (actualKMPrintedOverWire ℂ).wire).comp
        (a.wireTarget.toRingHom.comp (originalBToSurface ℂ)) := by
  apply MvPolynomial.ringHom_ext
  · intro k
    change actualD5KarRawParameterRead81 (actualKMPrintedOverWire ℂ) a.raw
      (MvPolynomial.C k) = nativeActualContractionGammaHom (actualKMPrintedOverWire ℂ).wire
        (a.wireTarget (originalBToSurface ℂ (MvPolynomial.C k)))
    rw [a.wireTargetReadGround]
    exact a.ground k
  · intro i
    change actualD5KarRawParameterRead81 (actualKMPrintedOverWire ℂ) a.raw
      (MvPolynomial.X i) = nativeActualContractionGammaHom (actualKMPrintedOverWire ℂ).wire
        (a.wireTarget (originalBToSurface ℂ (MvPolynomial.X i)))
    rw [a.wireTargetReadRawLinearBase,map_sum]
    simp only [map_mul]
    exact a.linear i

/-- The actual chosen normalized source geometry keeps the target
equivalence, the raw projection compatibility and normalized projection
on the very same original printed carrier. A standard named Kar model
choice will be indexed by precisely this computed record. -/
structure NormalizedMarkedGeometry where
  projection : (actualKMPrintedOverWire ℂ).carrier ⟶
    Spec (CommRingCat.of (ActualCBHAffineTraceBase ℂ))
  target : Surface ℂ ≃+* Surface ℂ
  rawWireRead : actualD5KarRawParameterRead81 (actualKMPrintedOverWire ℂ) a.raw =
      (nativeActualContractionGammaHom (actualKMPrintedOverWire ℂ).wire).comp
        (target.toRingHom.comp (originalBToSurface ℂ))
  normalizedReads : ∀ b : OriginalParameters ℂ,
    nativeActualContractionGammaHom projection
      ((originalKMFullAffineMomentBaseAlgEquiv ℂ).symm b)=
    nativeActualContractionGammaHom (actualKMPrintedOverWire ℂ).wire (originalBToSurface ℂ b)

def computedNormalizedGeometry : a.NormalizedMarkedGeometry where
  projection := a.normalized
  target := a.wireTarget
  rawWireRead := a.rawProjectionViaWireTarget
  normalizedReads := a.normalizedReads

#print axioms NativeActualPrintedKMLinearComparison81.hc
#print axioms NativeActualPrintedKMLinearComparison81.marking
#print axioms NativeActualPrintedKMLinearComparison81.wireTargetReadGround
#print axioms NativeActualPrintedKMLinearComparison81.rawProjectionViaWireTarget
#print axioms NativeActualPrintedKMLinearComparison81.computedNormalizedGeometry

#print axioms NativeActualPrintedKMLinearComparison81.normalizedReads
#print axioms NativeActualPrintedKMLinearComparison81.wireTargetReadRawLinearBase
end NativeActualPrintedKMLinearComparison81
end HigherReconstruction.D5ActualAffine
end
