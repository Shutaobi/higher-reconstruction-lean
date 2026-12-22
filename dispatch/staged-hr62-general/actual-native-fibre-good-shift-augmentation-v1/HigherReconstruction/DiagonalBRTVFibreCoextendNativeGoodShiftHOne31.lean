import HigherReconstruction.DiagonalBRTVFibreCoextendNativeGoodShiftCycles31

/-! The native degree-one quotient reads linearly as cycles of the
actual good bottom, using the same quotient map on representatives. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

def actualFibreQuotientHomHOneToGoodZero31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    DiagonalClasses.H (actualFibreQuotientHomCochain31 s J) (0+1) →ₗ[R]
      actualFibreQuotientHomGoodShiftZeroCycles31 s J :=
  (DiagonalClasses.exacts (actualFibreQuotientHomCochain31 s J) (0+1)).liftQ
    (actualFibreQuotientHomOneCyclesToGoodZero31 s J)
    (le_of_eq (actualFibreQuotientHomOneCyclesToGoodZero_ker31 s J).symm)

theorem actualFibreQuotientHomHOneToGoodZero_cls31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (z : DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1)) :
    actualFibreQuotientHomHOneToGoodZero31 s J
        (DiagonalClasses.cls (actualFibreQuotientHomCochain31 s J) (0+1) z) =
      actualFibreQuotientHomOneCyclesToGoodZero31 s J z := rfl

theorem actualFibreQuotientHomHOneToGoodZero_bijective31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    Function.Bijective (actualFibreQuotientHomHOneToGoodZero31 s J) := by
  let E := actualFibreQuotientHomCochain31 s J
  let f := actualFibreQuotientHomOneCyclesToGoodZero31 s J
  constructor
  · intro x y h
    obtain ⟨z, rfl⟩ := (DiagonalClasses.exacts E (0+1)).mkQ_surjective x
    obtain ⟨w, rfl⟩ := (DiagonalClasses.exacts E (0+1)).mkQ_surjective y
    have he : f z = f w := h
    have hk : z-w ∈ LinearMap.ker f :=
      (show z-w ∈ LinearMap.ker f ↔ f (z-w) = 0 from LinearMap.mem_ker).mpr
        ((f.map_sub z w).trans (sub_eq_zero.mpr he))
    have hE : z-w ∈ DiagonalClasses.exacts E (0+1) := by
      rw [← actualFibreQuotientHomOneCyclesToGoodZero_ker31 s J]
      exact hk
    change z.val-w.val ∈ DiagonalEnriched.boundaries E (0+1) at hE
    exact (DiagonalClasses.cls_eq z w).mpr hE
  · intro q
    obtain ⟨z,hz⟩ := actualFibreQuotientHomOneCyclesToGoodZero_surjective31 s J q
    exact ⟨DiagonalClasses.cls E (0+1) z, hz⟩

def actualFibreQuotientHomHOneGoodZeroEquiv31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    DiagonalClasses.H (actualFibreQuotientHomCochain31 s J) (0+1) ≃ₗ[R]
      actualFibreQuotientHomGoodShiftZeroCycles31 s J :=
  LinearEquiv.ofBijective (actualFibreQuotientHomHOneToGoodZero31 s J)
    (actualFibreQuotientHomHOneToGoodZero_bijective31 s J)

theorem actualFibreQuotientHomHOneGoodZeroEquiv_cls_val31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (z : DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1)) :
    (actualFibreQuotientHomHOneGoodZeroEquiv31 s J
      (DiagonalClasses.cls (actualFibreQuotientHomCochain31 s J) (0+1) z)).val =
      (LinearMap.range ((actualFibreQuotientHomCochain31 s J).d 0)).mkQ z.val := rfl

#print axioms actualFibreQuotientHomHOneToGoodZero_cls31
#print axioms actualFibreQuotientHomHOneToGoodZero_bijective31
#print axioms actualFibreQuotientHomHOneGoodZeroEquiv31
#print axioms actualFibreQuotientHomHOneGoodZeroEquiv_cls_val31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
