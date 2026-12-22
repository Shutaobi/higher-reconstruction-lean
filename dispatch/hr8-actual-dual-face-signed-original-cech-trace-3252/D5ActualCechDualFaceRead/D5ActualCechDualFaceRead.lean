import D5ActualCechEndFiniteProjectiveTrace

/-! Dualize local End over each actual chart ring, NOT over the
globally contracted base. The dual edge is the unique restriction
that evaluates on original restricted End numerators by the
actual structure scalar restriction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}

abbrev NativeActualCechCovectorSlot (U : Fin m → X.Opens) (T : X.Modules)
    (s : Finset (Fin m)) :=
  Module.Dual (X.presheaf.obj (op (nativeAtlasFiniteIntersection U s)))
    (NativeActualCechEndSlot U T s)

namespace NativeActualCechLocalizedFaces

def traceDualFace (P : NativeActualCechLocalizedFaces U T)
    {s t : Finset (Fin m)} (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
    (d : NativeActualCechCovectorSlot U T s) : NativeActualCechCovectorSlot U T t :=
  (P.traceRetract t ht).traceForm ((P.face hs h).map ((P.traceRetract s hs).traceForm.symm d))

theorem traceDualFace_reads (P : NativeActualCechLocalizedFaces U T)
    {s t : Finset (Fin m)} (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
    (d : NativeActualCechCovectorSlot U T s) (g : NativeActualCechEndSlot U T s) :
    P.traceDualFace hs ht h d ((P.face hs h).map g) =
      (X.presheaf.map (homOfLE (nativeAtlasFiniteIntersection_subset U h)).op).hom (d g) := by
  have read := P.perfectTrace_face hs ht h ((P.traceRetract s hs).traceForm.symm d) g
  rw [(P.traceRetract s hs).traceForm.apply_symm_apply d] at read
  exact read.symm

theorem traceDualFace_unique (P : NativeActualCechLocalizedFaces U T)
    {s t : Finset (Fin m)} (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
    (d : NativeActualCechCovectorSlot U T s) (e : NativeActualCechCovectorSlot U T t)
    (read : ∀ g : NativeActualCechEndSlot U T s,
      e ((P.face hs h).map g) =
        (X.presheaf.map (homOfLE (nativeAtlasFiniteIntersection_subset U h)).op).hom (d g)) :
    e = P.traceDualFace hs ht h d := by
  let V := nativeAtlasFiniteIntersection U s
  let W := nativeAtlasFiniteIntersection U t
  let k : W ≤ V := nativeAtlasFiniteIntersection_subset U h
  let R : CommRingCat.{u} := X.presheaf.obj (op V)
  let A : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R A := (X.presheaf.map (homOfLE k).op).hom.toAlgebra
  letI : Module R (NativeActualCechEndSlot U T t) := nativeActualEndOnOpenModule V W k T
  letI : IsScalarTower R A (NativeActualCechEndSlot U T t) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let r : NativeActualCechEndSlot U T s →ₗ[R] NativeActualCechEndSlot U T t := (P.face hs h).map
  let S : Submonoid R := P.denominators hs h
  letI : IsLocalization S A := P.ringLoc hs h
  letI : IsLocalizedModule S r := (P.face hs h).localizes
  let f := P.traceDualFace hs ht h d
  have eqR : e.restrictScalars R = f.restrictScalars R := by
    apply IsLocalizedModule.linearMap_ext (S:=S) (f:=r) (Algebra.linearMap R A)
    apply LinearMap.ext
    intro g
    exact (read g).trans (P.traceDualFace_reads hs ht h d g).symm
  apply LinearMap.ext
  intro g
  exact LinearMap.congr_fun eqR g

end NativeActualCechLocalizedFaces

#print axioms NativeActualCechLocalizedFaces.traceDualFace
#print axioms NativeActualCechLocalizedFaces.traceDualFace_reads
#print axioms NativeActualCechLocalizedFaces.traceDualFace_unique
end HigherReconstruction.D5ActualAffine
end
