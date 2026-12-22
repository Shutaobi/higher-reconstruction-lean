import HigherReconstruction.PeifferNodeOriginalCechGeneratorKernelReads31

/-! Coordinate maps on the same original scalar/anti pair, using
the actual chosen completed chart kernel equivalences and their
already checked original 1,a,b restriction readings. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

structure LiteralNodeActualChartCoordinates31 (R M K : Type u)
    [CommRing R] [AddCommGroup M] [Module R M] [Ring K] [Module R K] where
  read : (R × M) →ₗ[R] (K × K)
  scalar : R → K
  sourceA : M
  sourceB : M
  coordA : K
  coordB : K
  scalarZero : scalar 0 = 0
  scalarOne : scalar 1 = 1
  readScalar : ∀ x : R, read (x,0) = (scalar x,0)
  readA : read (0,sourceA) = (0,coordA)
  readB : read (0,sourceB) = (0,coordB)

section Coordinates
variable {R M U W K : Type u}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup U] [Module R U]
    [AddCommGroup W] [Module R W] [Ring K] [Module R K]
    {S L : Submodule R (U × W)}
    (e0 : R ≃ₗ[R] S) (e1 : M ≃ₗ[R] L) (p : (U × W) →ₗ[R] K)

private def nodeOriginalCechCoordinateRead31 : (R × M) →ₗ[R] (K × K) :=
  ((p.comp (S.subtype.comp e0.toLinearMap)).comp (LinearMap.fst R R M)).prod
    ((p.comp (L.subtype.comp e1.toLinearMap)).comp (LinearMap.snd R R M))

private def nodeOriginalChartProfile31
    (s : R → K) (A B : M) (a b : K) (s0 : s 0 = 0) (s1 : s 1 = 1)
    (rs : ∀ x : R, p (e0 x).val = s x) (ra : p (e1 A).val = a) (rb : p (e1 B).val = b) :
    LiteralNodeActualChartCoordinates31 R M K where
  read := nodeOriginalCechCoordinateRead31 e0 e1 p
  scalar := s
  sourceA := A
  sourceB := B
  coordA := a
  coordB := b
  scalarZero := s0
  scalarOne := s1
  readScalar x := by
    change (p (e0 x).val, p (e1 0).val) = (s x,0)
    have hz : (e1 (0 : M)).val = 0 := congrArg (fun t : L => t.val) (map_zero e1)
    rw [rs x, hz, map_zero]
  readA := by
    change (p (e0 0).val, p (e1 A).val) = (0,a)
    have hz : (e0 (0 : R)).val = 0 := congrArg (fun t : S => t.val) (map_zero e0)
    rw [hz, map_zero, ra]
  readB := by
    change (p (e0 0).val, p (e1 B).val) = (0,b)
    have hz : (e0 (0 : R)).val = 0 := congrArg (fun t : S => t.val) (map_zero e0)
    rw [hz, map_zero, rb]
end Coordinates

private def tensorNodeOriginalChartProfiles31 (D R U W M : Type u)
    [CommRing D] [CommRing R] [CommRing U] [CommRing W]
    [Algebra D R] [Algebra D U] [Algebra D W] [AddCommGroup M] [Module R M]
    {S L : Submodule R ((R ⊗[D] U) × (R ⊗[D] W))}
    (e0 : R ≃ₗ[R] S) (e1 : M ≃ₗ[R] L) (T : U) (J : W) (A B : M)
    (h0 : ∀ r : R, (e0 r).val = (r ⊗ₜ[D] (1 : U), r ⊗ₜ[D] (1 : W)))
    (hA : ∀ r : R, (e1 (r • A)).val = (r ⊗ₜ[D] (1 : U), r ⊗ₜ[D] J))
    (hB : ∀ r : R, (e1 (r • B)).val = (r ⊗ₜ[D] T, r ⊗ₜ[D] (1 : W))) :
    LiteralNodeActualChartCoordinates31 R M (R ⊗[D] U) ×
      LiteralNodeActualChartCoordinates31 R M (R ⊗[D] W) := by
  have hA1 : (e1 A).val = ((1 : R ⊗[D] U), (1 : R) ⊗ₜ[D] J) := by
    simpa only [one_smul, Algebra.TensorProduct.one_def] using hA (1 : R)
  have hB1 : (e1 B).val = ((1 : R) ⊗ₜ[D] T, (1 : R ⊗[D] W)) := by
    simpa only [one_smul, Algebra.TensorProduct.one_def] using hB (1 : R)
  exact
    (nodeOriginalChartProfile31 e0 e1 (LinearMap.fst R (R ⊗[D] U) (R ⊗[D] W))
      (fun c => c ⊗ₜ[D] (1 : U)) A B 1 ((1 : R) ⊗ₜ[D] T)
      (by simp) (Algebra.TensorProduct.one_def).symm
      (fun c => congrArg Prod.fst (h0 c)) (congrArg Prod.fst hA1) (congrArg Prod.fst hB1),
     nodeOriginalChartProfile31 e0 e1 (LinearMap.snd R (R ⊗[D] U) (R ⊗[D] W))
      (fun c => c ⊗ₜ[D] (1 : W)) A B ((1 : R) ⊗ₜ[D] J) 1
      (by simp) (Algebra.TensorProduct.one_def).symm
      (fun c => congrArg Prod.snd (h0 c)) (congrArg Prod.snd hA1) (congrArg Prod.snd hB1))

private abbrev nodeOriginalCoordinateAntiModule31 {k S : Type u}
    [Field k] [CommRing S] [Algebra k S] (r : Reflection k S) :
    Module r.base r.anti := Submodule.module r.anti

variable (k : Type u) [Field k] [NeZero (2 : k)]
attribute [local instance] literalNodeOriginalCompletionAlgebra31
  literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

private abbrev literalCompletedNodeProfileKernel0_31 :=
  LinearMap.ker (literalCompletedNodeChartDifferenceLinear31 k 0)

private abbrev literalCompletedNodeProfileKernel1_31 :=
  LinearMap.ker (literalCompletedNodeChartDifferenceLinear31 k 1)

/-- Read the original choice at its exact degree-one kernel type. The
original anti action is supplied as a term, not inferred from a class hole. -/
private abbrev literalCompletedNodeProfileLineTyped31 :
    letI : Module ↥(Formal k) ↥((reflection k).anti) :=
      nodeOriginalCoordinateAntiModule31 (reflection k)
    ↥((reflection k).anti) ≃ₗ[↥(Formal k)] ↥(literalCompletedNodeProfileKernel1_31 k) :=
  literalCompletedNodeActualLineReadEquiv31 k

def literalCompletedNodeOriginalChartProfiles31 :=
  @tensorNodeOriginalChartProfiles31 ↥(cone k) ↥(Formal k) ↥(chartU k) ↥(chartW k)
    ↥((reflection k).anti)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (inferInstanceAs (CommRing ↥(chartU k))) (inferInstanceAs (CommRing ↥(chartW k)))
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOriginalConeUAlgebra31 k)
    (literalNodeOriginalConeWAlgebra31 k)
    (inferInstanceAs (AddCommGroup ↥((reflection k).anti)))
    (nodeOriginalCoordinateAntiModule31 (reflection k))
    (literalCompletedNodeProfileKernel0_31 k) (literalCompletedNodeProfileKernel1_31 k)
    (literalCompletedNodeActualFixedReadEquiv31 k) (literalCompletedNodeProfileLineTyped31 k)
    (literalNodeTInU31 k) (literalNodeJInW31 k) (reflection k).A (reflection k).B
    (literalCompletedNodeActualScalarRestrictionRead31 k)
    (literalCompletedNodeActualARestRead31 k) (literalCompletedNodeActualBRestRead31 k)

def literalCompletedNodeOriginalChartCoordinatesU31 := (literalCompletedNodeOriginalChartProfiles31 k).1

def literalCompletedNodeOriginalChartCoordinatesW31 := (literalCompletedNodeOriginalChartProfiles31 k).2

#print axioms literalCompletedNodeOriginalChartCoordinatesU31
#print axioms literalCompletedNodeOriginalChartCoordinatesW31
end HigherReconstruction.ResidueDual.Node.Cech
end
