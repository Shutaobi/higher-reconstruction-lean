import D5ActualCechEndSectionFaces
import D5ActualFiniteProjectiveTraceLocalization

/-! Every actual nonempty slot in the existing ordered End(T)
Čech object has its canonical perfect chart trace. The exact
face equations use the SAME chosen T, literal finite
intersections, and verified ring/module localization. They
do not assume T free on the six entire charts. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}

namespace NativeActualCechLocalizedFaces

def traceRetract (P : NativeActualCechLocalizedFaces U T)
    (s : Finset (Fin m)) (hs : s.Nonempty) :
    ActualFiniteRetract (X.presheaf.obj (op (nativeAtlasFiniteIntersection U s)))
      (chartSections (nativeAtlasFiniteIntersection U s) T) := by
  let V := nativeAtlasFiniteIntersection U s
  let A : CommRingCat.{u} := X.presheaf.obj (op V)
  letI : Module.Finite A (chartSections V T) := P.fin s hs
  letI : Module.Projective A (chartSections V T) := P.proj s hs
  exact actualChooseFiniteRetract A (chartSections V T)

theorem perfectTrace_face (P : NativeActualCechLocalizedFaces U T)
    {s t : Finset (Fin m)} (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
    (f g : NativeActualCechEndSlot U T s) :
    (X.presheaf.map (homOfLE (nativeAtlasFiniteIntersection_subset U h)).op).hom
      ((P.traceRetract s hs).traceForm f g) =
      (P.traceRetract t ht).traceForm ((P.face hs h).map f) ((P.face hs h).map g) := by
  let V := nativeAtlasFiniteIntersection U s
  let W := nativeAtlasFiniteIntersection U t
  let k : W ≤ V := nativeAtlasFiniteIntersection_subset U h
  let R : CommRingCat.{u} := X.presheaf.obj (op V)
  let A : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R A := (X.presheaf.map (homOfLE k).op).hom.toAlgebra
  let S : Submonoid R := P.denominators hs h
  letI : IsLocalization S A := P.ringLoc hs h
  letI : Module R (chartSections W T) := nativeActualSectionModule V W k T
  letI : IsScalarTower R A (chartSections W T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let r : chartSections V T →ₗ[R] chartSections W T :=
    nativeActualSectionsRestriction V W k T
  letI : IsLocalizedModule S r := P.modLoc hs h
  let Q := actualFiniteRetract_at_localization (A := A) S r (P.traceRetract s hs)
  let F := P.face hs h
  have htrace := actualFiniteRetractTrace_reads_localization
    (P.traceRetract s hs) Q f g (F.map f) (F.map g) (F.reads f) (F.reads g)
  exact htrace.trans (ActualFiniteRetract.traceForm_independent Q.toRetract (P.traceRetract t ht)
    (F.map f) (F.map g))

end NativeActualCechLocalizedFaces

#print axioms NativeActualCechLocalizedFaces.traceRetract
#print axioms NativeActualCechLocalizedFaces.perfectTrace_face
end HigherReconstruction.D5ActualAffine
end
