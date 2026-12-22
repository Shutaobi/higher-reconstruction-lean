import D5ActualTransportGlobalEndPush

/-! The actual End transport along the fixed isomorphism over Spec R
is linear for the two literal contraction scalars. The proof uses
faithfulness of the original pushforward on End and the actual
section comparison, not a separate transported scalar action. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}} {R : CommRingCat.{u}}
variable (ε : X ≅ Y) (πX : X ⟶ Spec R) (πY : Y ⟶ Spec R)
variable (square : ε.inv ≫ πX = πY) (U : Y.Modules)
local notation "TX" => Functor.obj (nativeActualBundleTransportAlongIso ε) U
local notation "γX" => nativeActualContractionGammaHom πX
local notation "γY" => nativeActualContractionGammaHom πY

include square in
private theorem actualTransportEndPush_injective_of_original
    (hY : Function.Injective (nativeActualGlobalEndPush γY U)) :
    Function.Injective (nativeActualGlobalEndPush γX TX) := by
  letI := nativeActualGlobalSectionBaseModule γX TX
  letI := nativeActualGlobalSectionBaseModule γY U
  letI := nativeActualGlobalEndBaseAlgebra γX TX
  letI := nativeActualGlobalEndBaseAlgebra γY U
  let e := nativeActualTransportEndEquiv ε U
  let g := nativeActualTransportGlobalSectionsLinear ε πX πY square U
  intro x y h
  obtain ⟨x₀, rfl⟩ := e.surjective x
  obtain ⟨y₀, rfl⟩ := e.surjective y
  apply congrArg e
  apply hY
  apply LinearMap.ext
  intro k
  obtain ⟨z, rfl⟩ := g.surjective k
  have hz := congrArg (fun l : Module.End R (NativeActualGlobalSections TX) => g (l z)) h
  exact (nativeActualTransportGlobalEndPush_reads ε πX πY square U x₀ z).symm.trans
    (hz.trans (nativeActualTransportGlobalEndPush_reads ε πX πY square U y₀ z))

include square in
def nativeActualTransportGlobalEndLinear
    (hY : Function.Injective (nativeActualGlobalEndPush γY U)) :
    letI := nativeActualGlobalEndBaseAlgebra γX TX
    letI := nativeActualGlobalEndBaseAlgebra γY U
    End U ≃ₗ[R] End TX := by
  letI := nativeActualGlobalSectionBaseModule γX TX
  letI := nativeActualGlobalSectionBaseModule γY U
  letI := nativeActualGlobalEndBaseAlgebra γX TX
  letI := nativeActualGlobalEndBaseAlgebra γY U
  let e := nativeActualTransportEndEquiv ε U
  let g := nativeActualTransportGlobalSectionsLinear ε πX πY square U
  let p : End U →ₗ[R] Module.End R (NativeActualGlobalSections U) :=
    (nativeActualGlobalEndPush γY U).toLinearMap
  let q : End TX →ₗ[R] Module.End R (NativeActualGlobalSections TX) :=
    (nativeActualGlobalEndPush γX TX).toLinearMap
  refine { e.toEquiv with map_add' := map_add e, map_smul' := ?_ }
  intro r f
  apply actualTransportEndPush_injective_of_original ε πX πY square U hY
  apply LinearMap.ext
  intro x
  apply g.injective
  change g (q (e (r • f)) x) = g (q (r • e f) x)
  have h1 : g (q (e (r • f)) x) = p (r • f) (g x) :=
    nativeActualTransportGlobalEndPush_reads ε πX πY square U (r • f) x
  have h2 : g (q (e f) x) = p f (g x) :=
    nativeActualTransportGlobalEndPush_reads ε πX πY square U f x
  calc
    _ = p (r • f) (g x) := h1
    _ = r • p f (g x) := by simp only [p.map_smul, LinearMap.smul_apply]
    _ = r • g (q (e f) x) := congrArg (fun z => r • z) h2.symm
    _ = _ := by simp only [q.map_smul, LinearMap.smul_apply, g.map_smul]

include square in
theorem nativeActualTransportGlobalEndLinear_reads
    (hY : Function.Injective (nativeActualGlobalEndPush γY U)) (f : End U) :
    nativeActualTransportGlobalEndLinear ε πX πY square U hY f =
      nativeActualTransportEndEquiv ε U f := rfl

#print axioms nativeActualTransportGlobalEndLinear
#print axioms nativeActualTransportGlobalEndLinear_reads
end HigherReconstruction.D5ActualAffine
end
