import HigherReconstruction.PaperJoins.Sec078OriginalMarkedPushendFreeIdealGamma
import HigherReconstruction.NBCommon
import HigherReconstruction.FEGenerator
import HigherReconstruction.JFSource

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
open AlgebraicGeometry CategoryTheory
open D5ActualAffine D5ActualAffine.OriginalCurveMark D5Contact.Formal.Geometry.Cech
open scoped ModuleCat.Algebra
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic
open IsLocalRing ResidueDual.Series PCDual.GZ.Jacobi

/-- The MCM/free-on-regular and global-dimension bounds in the locus test use
the very same module as the VdB push. They are not extra axioms of the switch. -/
private theorem originalInputFiniteTest78
    {k R M : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [IsNoetherianRing R] [IsDomain R] [IsAdicComplete (maximalIdeal R) R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    (D : Input k R M) (iw : IW223.{0}) :
    Module.Finite k ((C R M).A k) ↔ Isolated R := by
  letI : CommRing D.S := D.ring
  letI : IsLocalRing D.S := D.localRing
  letI : IsNoetherianRing D.S := D.noetherian
  letI : IsDomain D.S := D.domain
  letI : Algebra k D.S := D.coeff
  letI : Algebra D.S R := D.quotient
  letI : IsScalarTower k D.S R := D.base
  letI : Module D.S M := D.action
  letI : IsScalarTower D.S R M := D.tower
  letI : IsScalarTower k D.S M := D.scalar
  letI : Module.Finite R M := D.finite
  exact HigherReconstruction.FiniteQuotient.Recognition.Periodic.isolated_generator D.eqn D.sys D.push.mcm k (D.order iw).bounds D.res

variable {k : Type} [Field k] {R U : CommRingCat.{0}}
  [Algebra k R] [Algebra k U] [IsDomain R] [IsDomain U]
  [IsLocalRing R] [IsLocalRing U] [IsNoetherianRing R] [IsNoetherianRing U]
  [IsAdicComplete (maximalIdeal R) R] [IsAdicComplete (maximalIdeal U) U]
  {X X' : Scheme.{0}} (α : X ⟶ Spec R) (β : X' ⟶ Spec U)
  [IsIso (nativeActualRelativeStructureUnit α).toDirectImageHom]
  [IsIso (nativeActualRelativeStructureUnit β).toDirectImageHom]
  {T S : X.Modules} {T' S' : X'.Modules}
  [Algebra k (CategoryTheory.End T)] [Algebra k (CategoryTheory.End T')]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2200000 in
/-- The original contraction algebra fixes the branch on both actual bases. The BW
list is only called in the infinite branch, once and on the original left algebra.
No second ordinary label or presentation of either Ginzburg algebra is used. -/
theorem originalContractionAlgebraBranch78
  (i₀ : nativeStructureModule X ⟶ T) (p₀ : T ⟶ nativeStructureModule X)
  (i₁ : S ⟶ T) (p₁ : T ⟶ S)
  (aa : i₀ ≫ p₀ = 𝟙 _) (ba : i₁ ≫ p₀ = 0)
  (ab : i₀ ≫ p₁ = 0) (bb : i₁ ≫ p₁ = 𝟙 _) (tot : p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 T)
  (i₀' : nativeStructureModule X' ⟶ T') (p₀' : T' ⟶ nativeStructureModule X')
  (i₁' : S' ⟶ T') (p₁' : T' ⟶ S')
  (aa' : i₀' ≫ p₀' = 𝟙 _) (ba' : i₁' ≫ p₀' = 0)
  (ab' : i₀' ≫ p₁' = 0) (bb' : i₁' ≫ p₁' = 𝟙 _) (tot' : p₀' ≫ i₀' + p₁' ≫ i₁' = 𝟙 T')
  (V : CategoryTheory.End T ≃ₐ[k] Module.End R ((sections78 α).obj T))
  (vnat : ∀ z : CategoryTheory.End T, V z = ((sections78 α).map z.asHom).hom)
  (V' : CategoryTheory.End T' ≃ₐ[k] Module.End U ((sections78 β).obj T'))
  (vnat' : ∀ z : CategoryTheory.End T', V' z = ((sections78 β).map z.asHom).hom)
  [jr : (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀))).IsTwoSided] [ju : (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀'))).IsTwoSided]
  (φcon :
    letI : Semiring (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) := (Ideal.Quotient.ring (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))).toSemiring
    letI : Semiring (CategoryTheory.End T' ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀')))) := (Ideal.Quotient.ring (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀')))).toSemiring
    (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) ≃ₐ[k] (CategoryTheory.End T' ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀')))))
  (DR : Input k R ((sections78 α).obj S)) (DU : Input k U ((sections78 β).obj S'))
  (iw : IW223.{0}) :
    letI : Semiring (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) := (Ideal.Quotient.ring (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))).toSemiring
    (Module.Finite k (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) ↔ Isolated R) ∧
    (Module.Finite k (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) ↔ Isolated U) ∧
    (Isolated R ↔ Isolated U) ∧
    ((¬ Module.Finite k (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) → Single.Listed k (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀))))) →
      (Module.Finite k (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) ∧ Isolated R ∧ Isolated U) ∨
      (¬ Module.Finite k (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) ∧ ¬ Isolated R ∧ ¬ Isolated U ∧
        Single.Listed k (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))))) := by
  letI : Semiring (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) := (Ideal.Quotient.ring (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))).toSemiring
  letI : Semiring (CategoryTheory.End T' ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀')))) := (Ideal.Quotient.ring (originalFactorIdeal78 (CategoryTheory.End.of (p₀' ≫ i₀')))).toSemiring
  obtain ⟨_,_,_,γR,_⟩ := originalMarkedContraction78
    (k:=k) α i₀ p₀ i₁ p₁ aa ba ab bb tot V vnat
  obtain ⟨_,_,_,γU,_⟩ := originalMarkedContraction78
    (k:=k) β i₀' p₀' i₁' p₁' aa' ba' ab' bb' tot' V' vnat'
  let cR := γR.trans (FiniteQuotient.Standard.actual (T:=R) (M:=(sections78 α).obj S) k)
  let cU := γU.trans (FiniteQuotient.Standard.actual (T:=U) (M:=(sections78 β).obj S') k)
  have l : Module.Finite k (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) ↔ Isolated R :=
    (finite_change cR).trans (originalInputFiniteTest78 DR iw)
  have s : Module.Finite k (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀)))) ↔ Isolated U :=
    (finite_change (φcon.trans cU)).trans (originalInputFiniteTest78 DU iw)
  refine ⟨l,s,l.symm.trans s,?_⟩
  intro bw
  by_cases h : Module.Finite k (CategoryTheory.End T ⧸ (originalFactorIdeal78 (CategoryTheory.End.of (p₀ ≫ i₀))))
  · exact Or.inl ⟨h,l.mp h,s.mp h⟩
  · exact Or.inr ⟨h,mt l.mpr h,mt s.mpr h,bw h⟩

#print axioms originalContractionAlgebraBranch78
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
end
