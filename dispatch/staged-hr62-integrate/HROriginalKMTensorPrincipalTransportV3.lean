import HROriginalKMTensorOpenEquiv

/-!
A principal-open ring equivalence over a specified R-base remains the
same literal principal open after tensoring, with the exact map on
the new whole chart.  This applies to the original chart intersection
rings regardless of flatness of the chosen arc.
-/

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorPrincipalTransport

open HROriginalKMTensorUniversalTools HROriginalKMTensorOpenMaps HROriginalKMTensorOpenEquiv
universe u
variable (R S E F : Type u) [CommRing R] [CommRing S] [CommRing E] [CommRing F]
variable [Algebra R S] [Algebra R E] [Algebra R F]
variable (d : E) (b : E →+* F) (hb : b.comp (algebraMap R E) = algebraMap R F)
variable (e : Localization.Away d ≃+* F)
variable (he : e.toRingHom.comp (oldOpenRead E d) = b)

private def mapAsAlgHom : E →ₐ[R] F := ⟨b, fun r => DFunLike.congr_fun hb r⟩

private abbrev OpenChartEquivType : Type u :=
  letI : Algebra R (Localization.Away d) := localChartBaseAlgebra R E d
  Localization.Away d ≃ₐ[R] F

private def openAsAlgEquiv : OpenChartEquivType R E F d := by
  letI : Algebra R (Localization.Away d) := localChartBaseAlgebra R E d
  exact {
    toRingEquiv := e
    commutes' r := (DFunLike.congr_fun he (algebraMap R E r)).trans (DFunLike.congr_fun hb r)
  }

def tensorInduced_map : S ⊗[R] E →+* S ⊗[R] F :=
  (Algebra.TensorProduct.map (AlgHom.id R S) (mapAsAlgHom R E F b hb)).toRingHom

private def baseIdentity : S ≃ₐ[R] S where
  toRingEquiv := RingEquiv.refl S
  commutes' := fun _ => rfl

private theorem baseIdentity_apply (x : S) : baseIdentity R S x = x := rfl

private def tensorOpenTransport : OpenThenTensor R S E d ≃+* S ⊗[R] F := by
  letI : Algebra R (Localization.Away d) := localChartBaseAlgebra R E d
  exact (Algebra.TensorProduct.congr (baseIdentity R S) (openAsAlgEquiv R E F d b hb e he)).toRingEquiv

private theorem tensorOpenTransport_whole :
    (tensorOpenTransport R S E F d b hb e he).toRingHom.comp (tensor_to_openTensor R S E d) =
      tensorInduced_map R S E F b hb := by
  letI : Algebra R (Localization.Away d) := localChartBaseAlgebra R E d
  apply tensorRingHom_ext R S E
  · apply RingHom.ext
    intro s
    change tensorOpenTransport R S E F d b hb e he (tensor_to_openTensor R S E d (tensorLeftRing R S E s)) =
      tensorInduced_map R S E F b hb (tensorLeftRing R S E s)
    rw [tensor_to_openTensor_left]
    change Algebra.TensorProduct.congr (baseIdentity R S) (openAsAlgEquiv R E F d b hb e he)
        (s ⊗ₜ[R] (1 : Localization.Away d)) =
      Algebra.TensorProduct.map (AlgHom.id R S) (mapAsAlgHom R E F b hb) (s ⊗ₜ[R] (1 : E))
    simp only [Algebra.TensorProduct.congr_tmul, Algebra.TensorProduct.map_tmul,
      map_one, baseIdentity_apply, AlgHom.id_apply]
  · apply RingHom.ext
    intro x
    change tensorOpenTransport R S E F d b hb e he (tensor_to_openTensor R S E d (tensorRightRing R S E x)) =
      tensorInduced_map R S E F b hb (tensorRightRing R S E x)
    rw [tensor_to_openTensor_right]
    change Algebra.TensorProduct.congr (baseIdentity R S) (openAsAlgEquiv R E F d b hb e he)
        ((1 : S) ⊗ₜ[R] oldOpenRead E d x) =
      Algebra.TensorProduct.map (AlgHom.id R S) (mapAsAlgHom R E F b hb) ((1 : S) ⊗ₜ[R] x)
    simp only [Algebra.TensorProduct.congr_tmul, Algebra.TensorProduct.map_tmul,
      baseIdentity_apply, AlgHom.id_apply]
    exact congrArg (fun y => (1 : S) ⊗ₜ[R] y) (DFunLike.congr_fun he x)

def actualTensorPrincipalTransport :
    TensorThenOpen R S E d ≃+* S ⊗[R] F :=
  (actualTensorOpenEquiv R S E d).symm.trans (tensorOpenTransport R S E F d b hb e he)

theorem actualTensorPrincipalTransport_reads (z : S ⊗[R] E) :
    actualTensorPrincipalTransport R S E F d b hb e he (algebraMap (S ⊗[R] E) (TensorThenOpen R S E d) z) =
      tensorInduced_map R S E F b hb z := by
  rw [← actualTensorOpenEquiv_reads_whole R S E d z]
  change tensorOpenTransport R S E F d b hb e he
      ((actualTensorOpenEquiv R S E d).symm ((actualTensorOpenEquiv R S E d) (tensor_to_openTensor R S E d z))) = _
  rw [RingEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (tensorOpenTransport_whole R S E F d b hb e he) z

#print axioms actualTensorPrincipalTransport
#print axioms actualTensorPrincipalTransport_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorPrincipalTransport
