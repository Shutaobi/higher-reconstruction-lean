import HigherReconstruction.DiagonalBRTVOriginalCompletedCoefficientMap21
import HigherReconstruction.FKVariable
import HigherReconstruction.ContactSeriesOrder

/-! The actual regular-sequence inputs for the completed coefficient
map. A strict prefix uses the original quotient by those coordinates;
the image of the next variable is regular there. The true finite jet
still uses a power of the full maximal ideal. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian FormalCoordinateErasure Characteristic.K.HExt.Polar
open FiniteQuotient.Recognition.Periodic
universe u v w
variable (k : Type u) (K : Type v) (I : Type w) [Field k] [Field K] [Algebra k K] [Fintype I]

private theorem quotientMul_injective_ofEq21 {R : Type*} [CommRing R]
    {U V : Ideal R} {x y : R} (h : U = V) (e : x = y)
    (hr : Function.Injective (fun r : R ⧸ V => Ideal.Quotient.mk V y * r)) :
    Function.Injective (fun r : R ⧸ U => Ideal.Quotient.mk U x * r) := by
  subst V
  subst y
  exact hr

theorem originalCompletedCoefficient_regularStep21 (s : Finset I) (i : I) (hi : i ∉ s) :
    let g := originalCompletedCoefficientMap21 k K I
    let J := Ideal.map g (coordinateIdeal (R:=k) s)
    Function.Injective (fun b : P K I ⧸ J => Ideal.Quotient.mk J (g (MvPowerSeries.X i)) * b) := by
  classical
  exact quotientMul_injective_ofEq21 (originalCompletedCoefficientMap_ideal21 k K I s)
    (originalCompletedCoefficientMap_X21 k K I i) ((BRTV.parameters K I).successive s i hi)

theorem originalCompletedCoefficient_orderedParameters21 :
    let l := (Finset.univ : Finset I).toList
    l.Nodup ∧ l.length = Fintype.card I ∧
    (l.map (MvPowerSeries.X : I → P k I)).map (originalCompletedCoefficientMap21 k K I) =
      l.map (MvPowerSeries.X : I → P K I) ∧
    Depth.ideal (l.map (MvPowerSeries.X : I → P k I)) = IsLocalRing.maximalIdeal (P k I) ∧
    Depth.ideal (l.map (MvPowerSeries.X : I → P K I)) = IsLocalRing.maximalIdeal (P K I) := by
  classical
  dsimp only
  refine ⟨Finset.nodup_toList _,?_,?_,?_,?_⟩
  · rw [Finset.length_toList,Finset.card_univ]
  · rw [List.map_map]
    apply congrArg (fun f : I → P K I => (Finset.univ : Finset I).toList.map f)
    funext i
    exact originalCompletedCoefficientMap_X21 k K I i
  · rw [Series.coordinates,Finset.toList_toFinset,Series.all_coordinates]
  · rw [Series.coordinates,Finset.toList_toFinset,Series.all_coordinates]

theorem originalContactJetIdeal_sameMaximal21 :
    ContactFormal.Series.coordIdeal k I = IsLocalRing.maximalIdeal (P k I) := by
  classical
  rw [← (BRTV.parameters k I).generate]
  simp only [ContactFormal.Series.coordIdeal,coordinateIdeal,Finset.coe_univ,Set.image_univ]

theorem originalCompletedCoefficientMap_contactJetPower21 (N : ℕ) :
    Ideal.map (originalCompletedCoefficientMap21 k K I) ((ContactFormal.Series.coordIdeal k I)^N) =
      (ContactFormal.Series.coordIdeal K I)^N := by
  rw [originalContactJetIdeal_sameMaximal21 k I,originalContactJetIdeal_sameMaximal21 K I,
    originalCompletedCoefficientMap_maximalPower21]

#print axioms originalCompletedCoefficient_regularStep21
#print axioms originalCompletedCoefficient_orderedParameters21
#print axioms originalContactJetIdeal_sameMaximal21
#print axioms originalCompletedCoefficientMap_contactJetPower21

end HigherReconstruction.PointRecovery.Morita.Z2
end
