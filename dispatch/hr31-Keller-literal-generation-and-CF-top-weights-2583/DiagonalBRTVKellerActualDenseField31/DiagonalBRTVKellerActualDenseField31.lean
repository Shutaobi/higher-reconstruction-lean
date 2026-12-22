import HigherReconstruction.DiagonalBRTVFramedThickHull31
import HigherReconstruction.DiagonalSignedStandard

/-! Narrow the external Keller-generation input to the actual
strictly full restriction of the same Panels on the given table;
all the generated-hull obligations on the Standard field are internal. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open Table.Graph Table.Walk

universe u v
variable {k : Type u} [Field k]

/-- The published split-generation comparison, instantiated on the same
degreewise literal restriction in the chosen Panels. Do not infer this
for arbitrary graded transfers that only satisfy an HH⁰ equation. -/
def Panels.LiteralDenseByGeneration31 (P : Panels.{u,v,v+1} k) : Prop :=
  ∀ {C : Category.{u,v,v+1} k} {U : DiagonalDGA.Algebra.{u,v} k}
    (F : (Table.single U).Embedding C.dg) (q : Total F),
    (∀ X : C.Obj, C.dg.Hull (F.obj ()) X) →
    (P.across (C:=solo U) (D:=C) F q).run.Bij

theorem framedActualKellerGeneration31 {A : Type v} [CommRing A] {p : Periodic A}
    (φ : k →+* A) (K : Probe A p) {U : DiagonalDGA.Algebra.{u,v} k}
    (F : (Table.single U).Embedding (framed φ (Cones.Thick φ K)).dg)
    (h : (F.obj ()).val = K) (X : (framed φ (Cones.Thick φ K)).Obj) :
    (framed φ (Cones.Thick φ K)).dg.Hull (F.obj ()) X := by
  have e : F.obj () = (⟨K,Cones.Thick.start⟩ : (framed φ (Cones.Thick φ K)).Obj) :=
    Subtype.ext h
  rw [e]
  exact Slice.framed_thick_generated_inside31 φ K X

theorem Panels.denseForActualStandard31
    (P : Panels.{u,max u v,(max u v)+1} k)
    (external : P.LiteralDenseByGeneration31)
    {A : Type (max u v)} [CommRing A] {p : Periodic A}
    (φ : k →+* A) (K : Probe A p) {U : DiagonalDGA.Algebra.{u,max u v} k}
    (F : (Table.single U).Embedding (framed φ (Cones.Thick φ K)).dg)
    (q : Total F) (h : (F.obj ()).val = K) :
    (P.across (C:=solo U) (D:=framed φ (Cones.Thick φ K)) F q).run.Bij :=
  external F q (framedActualKellerGeneration31 φ K F h)

#print axioms framedActualKellerGeneration31
#print axioms Panels.denseForActualStandard31
end HigherReconstruction.PointRecovery.Morita.Hoch
