import HigherReconstruction.DiagonalBRTVFoldSameEquationPartReduce31
import HigherReconstruction.DiagonalBRTVEntryCok

/-! Quotient the same specified source part by F and descend it via
exactly s.π. The resulting R-linear coordinate isomorphism retains
the given Fold reduction on every original quotient generator. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary
open PointRecovery PointRecovery.Morita DiagonalRight Axis.MatrixBar.FirstJet
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (U : Probe (P k I) (curvature F)) (n : ℤ)
variable {X : Type u} [AddCommGroup X] [Module (P k I) X]
local notation "S" => P k I

theorem actualFoldSameEquationPart_killed31 (x : X ⧸ actualFoldSameEquationRange31 F X) : F • x = 0 := by
  obtain ⟨y,rfl⟩ := (actualFoldSameEquationRange31 F X).mkQ_surjective x
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,rfl⟩

def actualFoldSameEquationReducedPartP31 (e : X ≃ₗ[S] U.obj.part n) :
    letI : Module S R := Module.compHom R s.π.toRingHom
    (X ⧸ actualFoldSameEquationRange31 F X) →ₗ[S] (Fold.Row U n → R) := by
  letI : Module S R := Module.compHom R s.π.toRingHom
  exact (actualFoldSameEquationRange31 F X).liftQ (actualFoldSameEquationPartReduce31 s U n e)
    (le_of_eq (actualFoldSameEquationPartReduce_ker31 s U n e).symm)

theorem actualFoldSameEquationReducedPartP_bijective31 (e : X ≃ₗ[S] U.obj.part n) :
    letI : Module S R := Module.compHom R s.π.toRingHom
    Function.Bijective (actualFoldSameEquationReducedPartP31 s U n e) := by
  letI : Module S R := Module.compHom R s.π.toRingHom
  constructor
  · apply (injective_iff_map_eq_zero (actualFoldSameEquationReducedPartP31 s U n e)).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (actualFoldSameEquationRange31 F X).mkQ_surjective x
    have hy : y ∈ LinearMap.ker (actualFoldSameEquationPartReduce31 s U n e) :=
      LinearMap.mem_ker.mpr hx
    rw [actualFoldSameEquationPartReduce_ker31 s U n e] at hy
    exact (Submodule.Quotient.mk_eq_zero _).mpr hy
  · intro x
    obtain ⟨y,hy⟩ := actualFoldSameEquationPartReduce_surjective31 s U n e x
    exact ⟨(actualFoldSameEquationRange31 F X).mkQ y,hy⟩

def actualFoldSameEquationReducedIso31 (e : X ≃ₗ[S] U.obj.part n) :
    letI : Module R (X ⧸ actualFoldSameEquationRange31 F X) := s.descend actualFoldSameEquationPart_killed31
    (X ⧸ actualFoldSameEquationRange31 F X) ≃ₗ[R] (Fold.Row U n → R) := by
  letI : Module S R := Module.compHom R s.π.toRingHom
  letI : Module R (X ⧸ actualFoldSameEquationRange31 F X) := s.descend actualFoldSameEquationPart_killed31
  let g := actualFoldSameEquationReducedPartP31 s U n e
  let h : (X ⧸ actualFoldSameEquationRange31 F X) →ₗ[R] (Fold.Row U n → R) :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := by
        intro r x
        obtain ⟨a,rfl⟩ := s.onto r
        change g (s.act (s.π a) x) = (s.π a) • g x
        rw [s.act_eq actualFoldSameEquationPart_killed31 a x]
        exact g.map_smul a x }
  exact LinearEquiv.ofBijective h (actualFoldSameEquationReducedPartP_bijective31 s U n e)

theorem actualFoldSameEquationReducedIso_mk31 (e : X ≃ₗ[S] U.obj.part n) (x : X) :
    actualFoldSameEquationReducedIso31 s U n e ((actualFoldSameEquationRange31 F X).mkQ x) =
      foldPartReduce31 s U n (e x) := rfl

#print axioms actualFoldSameEquationPart_killed31
#print axioms actualFoldSameEquationReducedPartP_bijective31
#print axioms actualFoldSameEquationReducedIso31
#print axioms actualFoldSameEquationReducedIso_mk31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
