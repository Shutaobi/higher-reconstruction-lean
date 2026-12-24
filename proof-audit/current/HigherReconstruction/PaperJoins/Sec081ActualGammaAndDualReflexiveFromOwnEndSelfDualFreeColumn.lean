import D5ActualFiniteGlobalSectionsFromAugmentation
import HigherReconstruction.D5GeoSelfDual

/-! The same physical O-projector supplies both actual Γ(V) and its dual
as honest linear retracts of the finite self-dual actual End(V). Thus the
central section reflexivity inputs need not be inferred from an arbitrary
marked algebra or a separate chosen McKay module. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
universe u
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1400000

theorem nativeActualGammaAndDualReflexiveOfOwnSplitSelfDualEnd81
    {Y : Scheme.{u}} {B : Type u} [CommRing B]
    (a : B →+* chartRing (⊤ : Y.Opens)) {V : Y.Modules}
    (j : nativeStructureModule Y ⟶ V) (p : V ⟶ nativeStructureModule Y)
    (split : j ≫ p = 𝟙 _)
    (finiteEnd : letI := nativeActualGlobalEndBaseAlgebra a V; Module.Finite B (End V))
    (selfDual : letI := nativeActualGlobalEndBaseAlgebra a V; End V ≃ₗ[B] Module.Dual B (End V)) :
    letI := nativeActualGlobalSectionBaseModule a V
    Module.IsReflexive B (NativeActualGlobalSections V) ∧
      Module.IsReflexive B (Module.Dual B (NativeActualGlobalSections V)) := by
  letI : Module B (NativeActualGlobalSections V) := nativeActualGlobalSectionBaseModule a V
  letI : Algebra B (End V) := nativeActualGlobalEndBaseAlgebra a V
  letI : Module.Finite B (End V) := finiteEnd
  letI : Module.IsReflexive B (End V) := Trace.reflexive selfDual
  letI : Module.IsReflexive B (Module.Dual B (End V)) := Module.equiv selfDual
  let col := nativeActualOriginalGlobalSectionColumn a p
  let ev := nativeActualGlobalEndEvalAtOriginalUnit a j
  have read (x : NativeActualGlobalSections V) : ev (col x)=x :=
    nativeActualOriginalGlobalSectionColumn_reads a p j split x
  constructor
  · apply Module.IsReflexive.of_split col ev
    exact LinearMap.ext read
  · apply Module.IsReflexive.of_split ev.dualMap col.dualMap
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    change f (ev (col x)) = f x
    rw [read]

#print axioms nativeActualGammaAndDualReflexiveOfOwnSplitSelfDualEnd81
end HigherReconstruction.D5ActualAffine
end
