import HigherReconstruction.PaperJoins.Sec081KarMarkedSignedSourceIso81

/-! Direct coefficient version. A comparison on the five prescribed functions
and ground scalars suffices for the actual same-sheaf marked opposite End. This
does not assume or assert equality of the two geometric maps to Spec H. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.KarMarkedSourceIso81
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open Moment.Transfer.Extending
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
variable {K : Type u} [Field K] [CharZero K] (G : OverWire K)
variable (ρ : G.carrier ⟶ Spec (CommRingCat.of (ActualCBHAffineTraceBase K)))

def readNamedKarFromCoefficients {P : Type u} [Ring P] [Algebra (ActualCBHAffineTraceBase K) P]
    (U : G.carrier.Modules) (hcoeff : ∀ b : OriginalParameters K,
      nativeActualContractionGammaHom ρ ((originalKMFullAffineMomentBaseAlgEquiv K).symm b) =
      nativeActualContractionGammaHom G.wire (originalBToSurface K b))
    (α : letI := sourceTraceEnd G ρ U
         P ≃ₐ[ActualCBHAffineTraceBase K] (End U)ᵐᵒᵖ) :
    letI : Algebra (OriginalParameters K) P :=
      Algebra.compHom P (originalKMFullAffineMomentBaseAlgEquiv K).symm.toRingEquiv.toRingHom
    letI := sourceCartanEnd G U
    P ≃ₐ[OriginalParameters K] (End U)ᵐᵒᵖ := by
  letI : Algebra (OriginalParameters K) P :=
    Algebra.compHom P (originalKMFullAffineMomentBaseAlgEquiv K).symm.toRingEquiv.toRingHom
  letI := sourceCartanEnd G U
  letI := sourceTraceEnd G ρ U
  refine { α.toRingEquiv with commutes' := ?_ }
  intro b
  let t := (originalKMFullAffineMomentBaseAlgEquiv K).symm b
  change α (algebraMap (ActualCBHAffineTraceBase K) P t) =
    MulOpposite.op (nativeActualGlobalEnd_scalarRingHom U
      (nativeActualContractionGammaHom G.wire (originalBToSurface K b)))
  refine (α.commutes t).trans ?_
  exact congrArg (fun q => MulOpposite.op (nativeActualGlobalEnd_scalarRingHom U q))
    (hcoeff b)

private theorem carrySourceSplit {X Y : Scheme.{u}}
    (ε : X ≅ Y) {T : Y.Modules}
    (o : (nativeActualBundleTransportAlongIso ε).obj (nativeStructureModule Y) ≅ nativeStructureModule X)
    (j : nativeStructureModule Y ⟶ T) (p : T ⟶ nativeStructureModule Y)
    (e₀ : T ⟶ T) (split : j ≫ p = 𝟙 _) (mark : p ≫ j = e₀) :
    ∃ (j' : nativeStructureModule X ⟶ (nativeActualBundleTransportAlongIso ε).obj T)
      (p' : (nativeActualBundleTransportAlongIso ε).obj T ⟶ nativeStructureModule X),
      j' ≫ p' = 𝟙 _ ∧ p' ≫ j' = (nativeActualBundleTransportAlongIso ε).map e₀ := by
  let F := nativeActualBundleTransportAlongIso ε
  refine ⟨o.inv ≫ F.map j, F.map p ≫ o.hom, ?_, ?_⟩
  · calc
      _ = o.inv ≫ F.map (j ≫ p) ≫ o.hom := by simp only [Functor.map_comp, Category.assoc]
      _ = o.inv ≫ F.map (𝟙 (nativeStructureModule Y)) ≫ o.hom := by rw [split]
      _ = o.inv ≫ (𝟙 (F.obj (nativeStructureModule Y))) ≫ o.hom :=
        congrArg (fun q => o.inv ≫ q ≫ o.hom) (F.map_id (nativeStructureModule Y))
      _ = _ := by rw [Category.id_comp, o.inv_hom_id]
  · calc
      _ = F.map p ≫ (o.hom ≫ o.inv) ≫ F.map j := by simp only [Category.assoc]
      _ = _ := by rw [o.hom_inv_id, Category.id_comp, ← Functor.map_comp, mark]

theorem oldMarkedChoice_of_namedKarOnCoefficients
    {P : Type u} [Ring P] [Algebra (ActualCBHAffineTraceBase K) P]
    (D : Extended (signedCartan K) P) (hD : Universal D)
    (hcoeff : ∀ b : OriginalParameters K,
      nativeActualContractionGammaHom ρ ((originalKMFullAffineMomentBaseAlgEquiv K).symm b) =
      nativeActualContractionGammaHom G.wire (originalBToSurface K b)) (U : G.carrier.Modules)
    (j : nativeStructureModule G.carrier ⟶ U)
    (p : U ⟶ nativeStructureModule G.carrier)
    (hs : j ≫ p = 𝟙 _)
    (α : letI := sourceTraceEnd G ρ U
         P ≃ₐ[ActualCBHAffineTraceBase K] (End U)ᵐᵒᵖ)
    (h₀ : MulOpposite.unop (α (D.E none)) = p ≫ j) :
    Nonempty (NativeActualOriginalKarMarkedChoice (transportedBundle G U)) := by
  let f := (originalKMFullAffineMomentBaseAlgEquiv K).symm.toRingEquiv
  letI : Algebra (OriginalParameters K) P := Algebra.compHom P f.toRingHom
  letI := sourceTraceEnd G ρ U
  letI := sourceCartanEnd G U
  letI := nativeActualOldCartanEndAlgebra (transportedBundle G U)
  let e := G.independentIso
  let E := namedToOldEnd G U
  let r := readNamedKarFromCoefficients G ρ U hcoeff α
  let Φ := r.trans (opImage E)
  let D₀ := pullMarkedCoefficients f.toRingHom D
    (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) (fun _ => rfl)
  have hD₀ : Universal D₀ := universal_restrict_equivalent_parameter
    f D hD (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) (fun _ => rfl)
  obtain ⟨j',p',split',mark'⟩ := carrySourceSplit
    e (nativeActualBundleStructureIsoAlongIso e) j p (p ≫ j) hs rfl
  refine ⟨{ unit := j', projection := p', isSplit := split',
            namedOpposite := imageDiagram D₀ Φ.toAlgHom,
            namedUniversal := imageDiagram_universal D₀ hD₀ Φ,
            namedFree := ?_ }⟩
  change E (MulOpposite.unop (α (D.E none))) = p' ≫ j'
  rw [h₀]
  exact mark'.symm

theorem oldMarkedChoice_of_five_source_coordinates
    {P : Type u} [Ring P] [Algebra (ActualCBHAffineTraceBase K) P]
    (D : Extended (signedCartan K) P) (hD : Universal D)
    (hC : ∀ a : K,
      nativeActualContractionGammaHom ρ
        ((originalKMFullAffineMomentBaseAlgEquiv K).symm (MvPolynomial.C a)) =
      nativeActualContractionGammaHom G.wire (originalBToSurface K (MvPolynomial.C a)))
    (hX : ∀ i : Fin 5,
      nativeActualContractionGammaHom ρ
        ((originalKMFullAffineMomentBaseAlgEquiv K).symm (MvPolynomial.X i)) =
      nativeActualContractionGammaHom G.wire (originalBToSurface K (MvPolynomial.X i))) (U : G.carrier.Modules)
    (j : nativeStructureModule G.carrier ⟶ U)
    (p : U ⟶ nativeStructureModule G.carrier)
    (hs : j ≫ p = 𝟙 _)
    (α : letI := sourceTraceEnd G ρ U
         P ≃ₐ[ActualCBHAffineTraceBase K] (End U)ᵐᵒᵖ)
    (h₀ : MulOpposite.unop (α (D.E none)) = p ≫ j) :
    Nonempty (NativeActualOriginalKarMarkedChoice (transportedBundle G U)) := by
  let l := (nativeActualContractionGammaHom ρ).comp
    (originalKMFullAffineMomentBaseAlgEquiv K).symm.toRingEquiv.toRingHom
  let r := (nativeActualContractionGammaHom G.wire).comp (originalBToSurface K)
  have h : l = r := MvPolynomial.ringHom_ext hC hX
  exact oldMarkedChoice_of_namedKarOnCoefficients G ρ D hD
    (fun b => DFunLike.congr_fun h b) U j p hs α h₀

#print axioms readNamedKarFromCoefficients
#print axioms oldMarkedChoice_of_namedKarOnCoefficients
#print axioms oldMarkedChoice_of_five_source_coordinates
end HigherReconstruction.D5ActualAffine.KarMarkedSourceIso81
end
