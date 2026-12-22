import HROriginalKMOldGenericFibreIso
import D5ActualOriginalOldBXCartanRead

/-! Compare the existing old double-principal window with its
literal Spec map. The exact fraction-field factor gives both a
point of the window and faithful restriction to its old target. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open HROriginalKMPrincipalRingScheme HROriginalFirstVWireSide
universe u
variable (K : Type u) [Field K]

theorem originalOldWireBXOpen_asSpecMap :
    originalOldWireBXOpen K = exactSpecMap (originalOldWireBXBaseRead K) := by
  simp only [originalOldWireBXOpen, exactPrincipalSpec, exactSpecMap,
    originalOldWireBXBaseRead, ← Spec.map_comp, CommRingCat.ofHom_comp]

variable [CharZero K] [IsDomain (HROriginalWireBase.Surface K)]

theorem originalOldWireBXBaseRead_injective : Function.Injective (originalOldWireBXBaseRead K) := by
  let A := HROriginalWireBase.Surface K
  let F := OriginalOldWireFunctionField K
  let f : A →+* F := algebraMap A F
  have hf : Function.Injective f := IsFractionRing.injective A F
  let g := originalOldWireBXToFaithfulField K f hf
  have hg (a : A) : g (originalOldWireBXBaseRead K a) = f a :=
    DFunLike.congr_fun (originalOldWireBXToFaithfulField_wire K f hf) a
  intro a b h
  apply hf
  exact (hg a).symm.trans ((congrArg g h).trans (hg b))

theorem originalOldWireBXSpec_nonempty :
    Nonempty (Spec (CommRingCat.of (OriginalOldWireBX K))) := by
  let A := HROriginalWireBase.Surface K
  let F := OriginalOldWireFunctionField K
  let f : A →+* F := algebraMap A F
  have hf : Function.Injective f := IsFractionRing.injective A F
  let x : Spec (CommRingCat.of F) := ⟨⊥, Ideal.bot_prime⟩
  exact ⟨(exactSpecMap (originalOldWireBXToFaithfulField K f hf)).base x⟩

theorem originalOldWireBXOpen_denseRange : DenseRange (originalOldWireBXOpen K).base := by
  rw [originalOldWireBXOpen_asSpecMap]
  let f := originalOldWireBXBaseRead K
  change DenseRange (PrimeSpectrum.comap f)
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mpr
  have h : RingHom.ker f = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot f).mp (originalOldWireBXBaseRead_injective K)
  rw [h]
  exact bot_le

#print axioms originalOldWireBXOpen_asSpecMap
#print axioms originalOldWireBXBaseRead_injective
#print axioms originalOldWireBXSpec_nonempty
#print axioms originalOldWireBXOpen_denseRange
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
