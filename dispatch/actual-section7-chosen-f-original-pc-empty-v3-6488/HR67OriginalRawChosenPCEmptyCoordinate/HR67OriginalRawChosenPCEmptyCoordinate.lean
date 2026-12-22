import HigherReconstruction.HR67GZOriginalNativeEmptyCoordinate
import HigherReconstruction.GZEndPCAugmentation
import HigherReconstruction.GZLiteralAllVertices

/-! The actual continuous chosen pre-deletion Raw F preserves the
original two-vertex augmentation on native PC elements. Its free
vertex and unit determine both vertex reads. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg
open scoped BigOperators Classical
variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
  {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "T₀" => (Test k (Option Unit) (Letter (Option Unit) J) (PCDual.GZ.gamma q))
local notation "T" => (Dual k T₀)
local notation "ℓ" => (Option Unit → k)
variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
  (Raw.forget (E.differential.pc none)).data)

def originalRawChosenPCRead : T →ₗ[k] ℓ := D.pcRead.comp F.f.f

theorem originalRawChosenPCRead_mul (x y : T) :
    originalRawChosenPCRead D E F (convolution x y) =
      originalRawChosenPCRead D E F x * originalRawChosenPCRead D E F y := by
  let S := Canonical.start R ((Standard.C R M).data k)
  have h : F.f.f (convolution x y) = S.data.pointed.mul (F.f.f x) (F.f.f y) := by
    have hm := F.mult x y
    change F.f.f ((E.differential.algebra none).pointed.mul x y) =
      S.data.pointed.mul (F.f.f x) (F.f.f y) at hm
    have hsource : (E.differential.algebra none).pointed.mul x y = convolution x y :=
      AlgebraData.mul_eq (E.differential.algebra none) x y
    exact (congrArg F.f.f hsource).symm.trans hm
  change D.pcRead (F.f.f (convolution x y)) = D.pcRead (F.f.f x) * D.pcRead (F.f.f y)
  rw [h,D.pc_read_mul]

theorem originalRawChosenPCRead_one :
    originalRawChosenPCRead D E F (unit (k:=k) (q:=Γq)) = 1 := by
  let S := Canonical.start R ((Standard.C R M).data k)
  have h : F.f.f (unit (k:=k) (q:=Γq)) = S.unit.one := F.one
  change D.pcRead (F.f.f (unit (q:=Γq))) = 1
  rw [h,D.pc_read_one]

private theorem originalRawPCEmpty_single_classical (j : Option Unit) :
    (Pi.single j (1 : k) : ℓ) =
      @Pi.single (Option Unit) (fun _ => k) _
        (fun u v => Classical.propDecidable (u = v)) j (1 : k) := by
  let d₀ : DecidableEq (Option Unit) := inferInstance
  let d₁ : DecidableEq (Option Unit) := fun u v => Classical.propDecidable (u = v)
  have hd : d₀ = d₁ := by
    funext u v
    exact Subsingleton.elim _ _
  exact congrArg (fun d : DecidableEq (Option Unit) =>
    @Pi.single (Option Unit) (fun _ => k) _ d j (1 : k)) hd

theorem originalRawChosenPCRead_vertex (j : Option Unit) :
    originalRawChosenPCRead D E F (vertex (k:=k) (q:=Γq) j) =
      (Pi.single j (1 : k) : ℓ) := by
  let S := Canonical.start R ((Standard.C R M).data k)
  let g := originalRawChosenPCRead D E F
  have h₀ : g (vertex (k:=k) (q:=Γq) none) = (Pi.single none (1 : k) : ℓ) := by
    have h : F.f.f (vertex (k:=k) (q:=Γq) none) = S.data.e := F.vertex
    change D.pcRead (F.f.f (vertex (q:=Γq) none)) = _
    rw [h,← D.pc_free]
    let z : ℓ := @Pi.single (Option Unit) (fun _ => k) _
      (fun u v => Classical.propDecidable (u = v)) none (1 : k)
    exact (D.pc_section_law z).trans (originalRawPCEmpty_single_classical (k:=k) none).symm
  cases j with
  | none => exact h₀
  | some j =>
    cases j
    have hsum : vertex (k:=k) (q:=Γq) none + vertex (q:=Γq) (some ()) = unit := by
      simpa only [Fintype.sum_option,Fintype.sum_unique] using (unit_sum (k:=k) (q:=Γq))
    have h₁ : g (vertex (q:=Γq) none) + g (vertex (q:=Γq) (some ())) = 1 :=
      (map_add g _ _).symm.trans ((congrArg g hsum).trans (originalRawChosenPCRead_one D E F))
    have hsing : (Pi.single none (1:k) : ℓ) + Pi.single (some ()) 1 = 1 := by
      funext j
      cases j with
      | none => simp
      | some j => cases j; simp
    have he : (Pi.single none (1:k) : ℓ) + g (vertex (q:=Γq) (some ())) =
        (Pi.single none (1:k) : ℓ) + Pi.single (some ()) 1 := by
      calc
        _ = g (vertex (q:=Γq) none) + g (vertex (q:=Γq) (some ())) :=
          congrArg (fun z : ℓ => z + g (vertex (q:=Γq) (some ()))) h₀.symm
        _ = 1 := h₁
        _ = _ := hsing.symm
    exact add_left_cancel he

theorem originalRawChosenPCRead_emptyCoordinate (x : T) (i : Option Unit) :
    originalRawChosenPCRead D E F x i = chart.values x (originalNativeEmptyPath Γq i) := by
  let S := Canonical.start R ((Standard.C R M).data k)
  let L : T →ₗ[k] k := (LinearMap.proj i).comp (originalRawChosenPCRead D E F)
  have hc : @Continuous _ _ (weak k T₀) ⊥ L := by
    letI : TopologicalSpace T := weak k T₀
    letI : TopologicalSpace S.space.E := weak k S.space.V
    letI : TopologicalSpace ℓ := ⊥
    letI : TopologicalSpace k := ⊥
    letI : DiscreteTopology ℓ := discreteTopology_bot _
    have hi : Continuous (fun c : ℓ => c i) := continuous_of_discreteTopology (f:=fun c : ℓ => c i)
    exact hi.comp (D.pc_read_continuous.comp F.cont)
  have h₁ : L (unit (q:=Γq)) = 1 := congrFun (originalRawChosenPCRead_one D E F) i
  have hm (u v : T) : L (convolution u v) = L u * L v :=
    congrFun (originalRawChosenPCRead_mul D E F u v) i
  have hj (j : Option Unit) : L (vertex (q:=Γq) j) =
      (@Pi.single (Option Unit) (fun _ => k) _
        (fun u v => Classical.propDecidable (u = v)) j (1 : k)) i :=
    (congrFun (originalRawChosenPCRead_vertex D E F j) i).trans
      (congrFun (originalRawPCEmpty_single_classical (k:=k) j) i)
  exact originalNativeContinuousCharacter_emptyCoordinate i L hc h₁ hm hj x

#print axioms originalRawChosenPCRead_mul
#print axioms originalRawChosenPCRead_vertex
#print axioms originalRawChosenPCRead_emptyCoordinate
end HigherReconstruction.FiniteQuotient.Recognition
end
