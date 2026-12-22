import HigherReconstruction.DiagonalBRTVFoldPartReduction31

/-! The already given Fold reduction, precomposed by a stated
ambient part isomorphism. Its precise kernel is the original equation
times that very source part, and the coefficients are reduced by s.π. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary
open PointRecovery PointRecovery.Morita DiagonalRight Axis.MatrixBar.FirstJet
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (U : Probe (P k I) (curvature F)) (n : ℤ)
variable {X : Type u} [AddCommGroup X] [Module (P k I) X]
local notation "S" => P k I

abbrev actualFoldSameEquationRange31 (F : S) (X : Type u) [AddCommGroup X] [Module S X] : Submodule S X :=
  LinearMap.range (F • (LinearMap.id : X →ₗ[S] X))

def actualFoldSameEquationPartReduce31 (e : X ≃ₗ[S] U.obj.part n) :
    letI : Module S R := Module.compHom R s.π.toRingHom
    X →ₗ[S] (Fold.Row U n → R) := by
  letI : Module S R := Module.compHom R s.π.toRingHom
  refine { toFun := fun x => foldPartReduce31 s U n (e x)
           map_add' := ?_
           map_smul' := ?_ }
  · intro x y
    funext i
    change foldPartReduce31 s U n (e (x+y)) i =
      foldPartReduce31 s U n (e x) i + foldPartReduce31 s U n (e y) i
    rw [map_add]
    exact foldPartReduce31_add s U n (e x) (e y) i
  · intro a x
    funext i
    change foldPartReduce31 s U n (e (a • x)) i = s.π a * foldPartReduce31 s U n (e x) i
    rw [map_smul]
    exact foldPartReduce31_smul s U n a (e x) i

theorem actualFoldSameEquationPartReduce_surjective31 (e : X ≃ₗ[S] U.obj.part n) :
    letI : Module S R := Module.compHom R s.π.toRingHom
    Function.Surjective (actualFoldSameEquationPartReduce31 s U n e) := by
  letI : Module S R := Module.compHom R s.π.toRingHom
  intro y
  obtain ⟨x,hx⟩ := foldPartReduce31_onto s U n y
  exact ⟨e.symm x, (congrArg (foldPartReduce31 s U n) (e.apply_symm_apply x)).trans hx⟩

theorem actualFoldSameEquationPartReduce_ker31 (e : X ≃ₗ[S] U.obj.part n) :
    letI : Module S R := Module.compHom R s.π.toRingHom
    LinearMap.ker (actualFoldSameEquationPartReduce31 s U n e) = actualFoldSameEquationRange31 F X := by
  letI : Module S R := Module.compHom R s.π.toRingHom
  ext x
  constructor
  · intro hx
    have hz : foldPartReduce31 s U n (e x) = 0 := LinearMap.mem_ker.mp hx
    obtain ⟨y,hy⟩ := (foldPartReduce31_ker s U n (e x)).mp hz
    refine ⟨e.symm y, e.injective ?_⟩
    change e (F • e.symm y) = e x
    rw [map_smul,e.apply_symm_apply,hy]
  · rintro ⟨y,rfl⟩
    apply LinearMap.mem_ker.mpr
    change foldPartReduce31 s U n (e (F • y)) = 0
    exact (foldPartReduce31_ker s U n _).mpr ⟨e y,(map_smul e F y).symm⟩

#print axioms actualFoldSameEquationPartReduce31
#print axioms actualFoldSameEquationPartReduce_surjective31
#print axioms actualFoldSameEquationPartReduce_ker31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
