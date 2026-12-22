import D5ActualCechSameCoverHZeroWithRead

/-! The actual global H⁰ comparison is characterized not only by
scalars and the free vertex: any original endomorphism acts on
every incoming section along its actual inverse chart unit. This
reads the verified H⁰ equality, not a new candidate End isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}
variable {C : NativeActualCechPullbackData g U T T' aX aY} {P : NativeActualCechLocalizedFaces U T}

theorem ringIso_one_tmul_acts_on_actual_inverse_section
    (H : NativeActualGlobalHZeroWithRead C P) (f : End T)
    (s : Intersection m 0) (x : chartSections (nativeActualCechZeroOpen U s) T) :
    let W := nativeActualCechZeroOpen U s
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    evalLinear (g ⁻¹ᵁ W) T' (H.ringIso ((1 : A) ⊗ₜ[B] f)) (C.unitNat.app (op W) x) =
      C.unitNat.app (op W) (evalLinear W T f x) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  let W := nativeActualCechZeroOpen U s
  let e := nativeAtlasFiniteIntersection_preimage g U s.val
  let hs := orderedCechIntersection_nonempty s
  let PU := C.pullSection s.val hs
  let Γ := H.ringIso ((1 : A) ⊗ₜ[B] f)
  have r := H.reads ((1 : A) ⊗ₜ[B] f)
  rw [base_tmul] at r
  have atS := congrFun r s
  rw [C.compareZeroAlgebra_tmul] at atS
  change evalLinear (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s) T' Γ =
    nativeActualEndOpenAlgebraCongr aY T' e
      (PU.actualOuterEndPullbackAlg (C.pullRing s.val hs) (P.fin s.val hs) (P.proj s.val hs)
        ((1 : A) ⊗ₜ[B] evalLinear W T f)) at atS
  have exactLocal := (nativeActualEndOpenAlgebraCongr aY T' e).injective
    ((nativeActualEndOpenAlgebraCongr_eval aY T' e Γ).trans atS)
  change evalLinear (g ⁻¹ᵁ W) T' Γ (C.unitNat.app (op W) x) =
    C.unitNat.app (op W) (evalLinear W T f x)
  rw [C.reads s.val hs x, C.reads s.val hs (evalLinear W T f x), exactLocal]
  have y := PU.actualOuterEndPullbackAlg_tmul_same_sections
    (C.pullRing s.val hs) (P.fin s.val hs) (P.proj s.val hs) (1 : A) (evalLinear W T f) x
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  have unit : (nativeActualOpenBaseScalar aY (g ⁻¹ᵁ W) (1 : A) : D) = (1 : D) := map_one _
  simpa only [unit, one_smul] using y

#print axioms ringIso_one_tmul_acts_on_actual_inverse_section
end HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
end
