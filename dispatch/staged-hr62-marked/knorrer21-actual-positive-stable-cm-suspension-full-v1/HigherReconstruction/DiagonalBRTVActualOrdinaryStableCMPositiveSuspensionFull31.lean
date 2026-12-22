import HigherReconstruction.DiagonalBRTVActualFrobeniusPositiveSuspensionFunctor31
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! Fullness of the actual positive suspension on the original stable
MCM category. Lift a quotient arrow through the target's own p using
the source's own finite free middle, then factor the restriction
through the target's own kernel. No inverse or triangle is asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
open _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

variable {R : Type} [CommRing R] [IsLocalRing R] {d : ℕ} {A B : CMObj R d}
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualFrobeniusChosenSuspension_liftBack31
    (E : ActualFrobeniusProjectiveRow31 A) (H : ActualFrobeniusProjectiveRow31 B)
    (v : E.S.val.M →ₗ[R] H.S.val.M) :
    ∃ (f : A.val.M →ₗ[R] B.val.M) (u : E.J.val.M →ₗ[R] H.J.val.M),
      (∀ x, u (E.row.i x) = H.row.i (f x)) ∧
      (∀ y, v (E.row.p y) = H.row.p (u y)) := by
  letI : Module.Free R E.J.val.M := E.free
  letI : Module.Projective R E.J.val.M := inferInstance
  obtain ⟨u,hu⟩ := Module.projective_lifting_property H.row.p (v.comp E.row.p) H.row.onto
  have hv (y : E.J.val.M) : H.row.p (u y) = v (E.row.p y) :=
    LinearMap.congr_fun hu y
  have hz (x : A.val.M) : H.row.p ((u.comp E.row.i) x) = 0 :=
    (hv (E.row.i x)).trans ((congrArg (fun z : E.S.val.M => v z) (E.row.zero x)).trans (map_zero v))
  obtain ⟨f,hf⟩ := H.row.factor (u.comp E.row.i) hz
  exact ⟨f,u,fun x => (hf x).symm,fun y => (hv y).symm⟩

variable {k I : Type} [Field k] [Fintype I] [Algebra k R] {F : P k I} (s : Fibre k R F)

theorem actualOrdinaryStableCMPositiveSuspension_full31 (aAff : Affine F)
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) :
    letI := actualOrdinaryStableCMCategory31 R d
    (actualOrdinaryStableCMPositiveSuspensionFunctor31 s aAff hcard hBase).Full := by
  letI := actualOrdinaryStableCMCategory31 R d
  constructor
  intro A B x
  let E := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase A
  let H := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase B
  let x₀ : StableHom R E.S.val.M H.S.val.M := x
  obtain ⟨v,hv⟩ := (nulls R E.S.val.M H.S.val.M).mkQ_surjective x₀
  obtain ⟨f,u,hi,hp⟩ := actualFrobeniusChosenSuspension_liftBack31 E H v
  refine ⟨actualOrdinaryStableCMClass31 R d (U:=A) (V:=B) f,?_⟩
  exact (actualOrdinaryStableCMPositiveSuspension_map_of_lift31 s aAff hcard hBase
    (A:=A) (B:=B) f u v hi hp).trans hv

#print axioms actualFrobeniusChosenSuspension_liftBack31
#print axioms actualOrdinaryStableCMPositiveSuspension_full31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
