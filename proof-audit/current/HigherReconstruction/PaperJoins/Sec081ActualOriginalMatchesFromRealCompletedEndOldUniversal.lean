import HigherReconstruction.GKRestrict
import HigherReconstruction.FVNonzero

/-! The actual End comparison of the original completed bundle, together
with its literal free projector and the old universal Cartan diagram,
gives the marked ordinary stable comparison.  There is no auxiliary
Trace.Frame, OnGerm, or assumed ordinary Realizes/Matches. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap
open Edge Disk GenericDoubleRoot Singular Affine Cech BalancedModel
open FiniteQuotient FiniteQuotient.Standard
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] Disk.Ordered.scalars local_ring noeth
variable {K : Type u} [Field K] [CharZero K] {c : K}
variable {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
  [Module K M] [IsScalarTower K (Local.BaseRing c) M]
  [Module.Finite (Local.BaseRing c) M]
variable [Algebra (Cartan K) (Base K)] {Λ : Type u} [Ring Λ] [Algebra (Cartan K) Λ]
  [Algebra (Surface c) (Specialized K Λ)]
local notation "Rloc" => Local.BaseRing c
local notation "W" => GermTensor c (Specialized K Λ)

def originalPhysicalStableSymbolsOfOldEnd81
    (H : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Λ)
    (F : W ≃ₐ[Rloc] Module.End Rloc (Rloc × M)) : Symbols (Stable Rloc M) :=
  ⟨fun j => Ideal.Quotient.mk (freeIdeal Rloc M) (clip (F (both c (H.E (some j))))),
    fun a => Ideal.Quotient.mk (freeIdeal Rloc M) (clip (F (both c (H.X a))))⟩

theorem originalActualMatchesFromRealEndAndOldUniversal81
    [Module.Finite Rloc W]
    (H : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Λ)
    (univ : Extending.Universal H)
    (mark : algebraMap (Cartan K) (Base K)=parameter c)
    (act : DiskAction c (Specialized K Λ))
    (F : W ≃ₐ[Rloc] Module.End Rloc (Rloc × M))
    (free : F (both c (H.E none))=(C Rloc M).e)
    (nonfree : ¬Module.Free Rloc M) :
    Identified (originalPhysicalStableSymbolsOfOldEnd81 H F) := by
  let A := Extending.DeleteAt (H.E none)
  let q : Λ→ₐ[Cartan K]A := Extending.out (Cartan K) (H.E none)
  have qlaw : QuotientBy q (H.E none) := Extending.at_none H
  obtain ⟨sA,q',eq,actA⟩ := induced (base (Base K) q) (Delete.tensor (Base K) qlaw).onto act
  let B := Specialized K A
  letI germAlgK81 : Algebra K (GermTensor c B) := Algebra.compHom _ (algebraMap K Rloc)
  letI : SMul K (GermTensor c B) := germAlgK81.toSMul
  letI : IsScalarTower K Rloc (GermTensor c B) := IsScalarTower.of_algebraMap_eq
    (R:=K) (S:=Rloc) (A:=GermTensor c B) (fun _ => rfl)
  have law : QuotientBy (base Rloc q') (both c (H.E none)) :=
    Delete.twice (Base K) Rloc qlaw eq
  let ψ := Delete.comparison K F (base Rloc q') law free
  letI : Nontrivial (Stable Rloc M) := nonzero_stable nonfree
  letI : Nontrivial (GermTensor c B) := ψ.injective.nontrivial
  letI : Module.Finite Rloc (GermTensor c B) := Module.Finite.of_surjective (base Rloc q').toLinearMap law.onto
  let D := Extending.erase qlaw
  let p := disk_presented mark (Extending.deleted qlaw univ)
  obtain ⟨Φ,hΦ,_⟩ := formal_series p actA
  let φ := ψ.trans Φ
  have eval (x : W) :
      φ (Ideal.Quotient.mk (freeIdeal Rloc M) (clip (F x))) = Φ (base Rloc q' x) := by
    change Φ (ψ (Ideal.Quotient.mk (freeIdeal Rloc M) (clip (F x)))) = _
    rw [←Delete.comparison_inv K F (base Rloc q') law free x,ψ.apply_symm_apply]
  have lift := lifting eq mark (D:=D) (v:=H.E) (w:=H.X) (fun _ => rfl) (fun _ => rfl)
  refine ⟨φ,?_,?_,?_⟩
  · intro j
    change φ (Ideal.Quotient.mk _ (clip (F (both c (H.E (some j)))))) = _
    rw [eval]
    change Φ (base Rloc q' ((both c ∘ H.E) (some j))) = _
    rw [lift.1 j,hΦ,p.toSeries_e]
  · intro a
    change φ (Ideal.Quotient.mk _ (clip (F (both c (H.X a))))) = _
    rw [eval]
    change Φ (base Rloc q' ((both c ∘ H.X) a)) = _
    rw [lift.2 a,hΦ,p.toSeries_a]
  · intro a
    let r : Rloc := Ideal.Quotient.mk (Local.equation c) (Section.axis a)
    have hs : Ideal.Quotient.mk (freeIdeal Rloc M) (clip (F (algebraMap Rloc W r))) =
        scalarAt c M a := by
      rw [F.commutes]
      rfl
    rw [←hs,eval,AlgHom.commutes,central actA,hΦ,AlgHom.commutes]

#print axioms originalActualMatchesFromRealEndAndOldUniversal81
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap
end
