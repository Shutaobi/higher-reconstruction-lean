import HigherReconstruction.DiagonalBRTVActualFrobeniusPositiveSuspensionFunctor31
import HigherReconstruction.DiagonalBRTVActualOrdinaryStableCMThetaRead31
import HigherReconstruction.DiagonalBRTVFiniteProjectiveFactorStableClassRead21
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! Faithfulness of the actual positive suspension. A zero stable
difference of the quotient maps lifts through the actual target free
middle. Subtract this lift from the original middle-map difference,
then read the exact target kernel. This recovers a finite-free factor
of the difference of the original maps. No negative shift is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
open _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

variable {R : Type} [CommRing R] [IsLocalRing R] {d : ℕ} {A B : CMObj R d}
variable (E : ActualFrobeniusProjectiveRow31 A) (H : ActualFrobeniusProjectiveRow31 B)
variable (K : ActualFrobeniusProjectiveRow31 E.S)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

include K in
theorem actualFrobeniusChosenSuspension_nullDifference_liftsThroughQuotient31
    (v v' : E.S.val.M →ₗ[R] H.S.val.M)
    (he : (nulls R E.S.val.M H.S.val.M).mkQ v = (nulls R E.S.val.M H.S.val.M).mkQ v') :
    ∃ t : E.S.val.M →ₗ[R] H.J.val.M, v-v' = H.row.p.comp t := by
  obtain ⟨l,hl⟩ := actualOrdinaryStableCM_nullFactorsThroughChosenFree31 K v v' he
  letI : Module.Free R K.J.val.M := K.free
  letI : Module.Projective R K.J.val.M := inferInstance
  obtain ⟨l',hl'⟩ := Module.projective_lifting_property H.row.p l H.row.onto
  let t : E.S.val.M →ₗ[R] H.J.val.M := l'.comp K.row.i
  have ht : H.row.p.comp t = l.comp K.row.i :=
    LinearMap.ext fun x => LinearMap.congr_fun hl' (K.row.i x)
  exact ⟨t,hl.trans ht.symm⟩

include K in
theorem actualFrobeniusChosenSuspension_classReflected31
    (f g : A.val.M →ₗ[R] B.val.M) (u u' : E.J.val.M →ₗ[R] H.J.val.M)
    (v v' : E.S.val.M →ₗ[R] H.S.val.M)
    (hu : ∀ x, u (E.row.i x) = H.row.i (f x))
    (hu' : ∀ x, u' (E.row.i x) = H.row.i (g x))
    (hv : ∀ y, v (E.row.p y) = H.row.p (u y))
    (hv' : ∀ y, v' (E.row.p y) = H.row.p (u' y))
    (he : (nulls R E.S.val.M H.S.val.M).mkQ v = (nulls R E.S.val.M H.S.val.M).mkQ v') :
    (nulls R A.val.M B.val.M).mkQ f = (nulls R A.val.M B.val.M).mkQ g := by
  obtain ⟨t,ht⟩ := actualFrobeniusChosenSuspension_nullDifference_liftsThroughQuotient31 E H K v v' he
  let z : E.J.val.M →ₗ[R] H.J.val.M := (u-u') - t.comp E.row.p
  have hz (y : E.J.val.M) : H.row.p (z y) = 0 := by
    have hq : v (E.row.p y) - v' (E.row.p y) = H.row.p (t (E.row.p y)) :=
      LinearMap.congr_fun ht (E.row.p y)
    change H.row.p (u y - u' y - t (E.row.p y)) = 0
    rw [map_sub,map_sub,← hv y,← hv' y,hq,sub_self]
  obtain ⟨l,hl⟩ := H.row.factor z hz
  have hh : f-g = l.comp E.row.i := by
    refine LinearMap.ext fun x => H.row.inj ?_
    change H.row.i (f x - g x) = H.row.i (l (E.row.i x))
    calc
      _ = H.row.i (f x) - H.row.i (g x) := map_sub H.row.i (f x) (g x)
      _ = u (E.row.i x) - u' (E.row.i x) :=
        congrArg₂ (fun a b : H.J.val.M => a-b) (hu x).symm (hu' x).symm
      _ = z (E.row.i x) := by
        change u (E.row.i x) - u' (E.row.i x) =
          u (E.row.i x) - u' (E.row.i x) - t (E.row.p (E.row.i x))
        rw [E.row.zero,map_zero,sub_zero]
      _ = _ := (hl (E.row.i x)).symm
  letI : Module.Free R E.J.val.M := E.free
  letI : Module.Finite R E.J.val.M := E.J.val.finite
  letI : Module.Projective R E.J.val.M := inferInstance
  exact mkQ_eq_of_finiteProjectiveFactor21 f g E.row.i l hh

variable {k I : Type} [Field k] [Fintype I] [Algebra k R] {F : P k I} (s : Fibre k R F)

theorem actualOrdinaryStableCMPositiveSuspension_faithful31 (aAff : Affine F)
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) :
    letI := actualOrdinaryStableCMCategory31 R d
    (actualOrdinaryStableCMPositiveSuspensionFunctor31 s aAff hcard hBase).Faithful := by
  letI := actualOrdinaryStableCMCategory31 R d
  refine ⟨?_⟩
  intro A B x y hxy
  let E := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase A
  let H := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase B
  let K := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase E.S
  let G := actualOrdinaryStableCMPositiveSuspensionFunctor31 s aAff hcard hBase
  let N := nulls R A.val.M B.val.M
  obtain ⟨f,hf⟩ := N.mkQ_surjective (show StableHom R A.val.M B.val.M from x)
  obtain ⟨g,hg⟩ := N.mkQ_surjective (show StableHom R A.val.M B.val.M from y)
  obtain ⟨u,v,hi,hp⟩ := actualFrobeniusChosenSuspension_liftExists31 E H f
  obtain ⟨u',v',hi',hp'⟩ := actualFrobeniusChosenSuspension_liftExists31 E H g
  let f₀ : A ⟶ B := actualOrdinaryStableCMClass31 R d (U:=A) (V:=B) f
  let g₀ : A ⟶ B := actualOrdinaryStableCMClass31 R d (U:=A) (V:=B) g
  have hfv : G.map f₀ = (nulls R E.S.val.M H.S.val.M).mkQ v :=
    actualOrdinaryStableCMPositiveSuspension_map_of_lift31 s aAff hcard hBase (A:=A) (B:=B) f u v hi hp
  have hgv : G.map g₀ = (nulls R E.S.val.M H.S.val.M).mkQ v' :=
    actualOrdinaryStableCMPositiveSuspension_map_of_lift31 s aAff hcard hBase (A:=A) (B:=B) g u' v' hi' hp'
  have he : (nulls R E.S.val.M H.S.val.M).mkQ v = (nulls R E.S.val.M H.S.val.M).mkQ v' := calc
    _ = G.map f₀ := hfv.symm
    _ = G.map x := congrArg (fun z : A ⟶ B => G.map z) hf
    _ = G.map y := hxy
    _ = G.map g₀ := (congrArg (fun z : A ⟶ B => G.map z) hg).symm
    _ = _ := hgv
  exact hf.symm.trans ((actualFrobeniusChosenSuspension_classReflected31 E H K
    f g u u' v v' hi hi' hp hp' he).trans hg)

#print axioms actualFrobeniusChosenSuspension_nullDifference_liftsThroughQuotient31
#print axioms actualFrobeniusChosenSuspension_classReflected31
#print axioms actualOrdinaryStableCMPositiveSuspension_faithful31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
