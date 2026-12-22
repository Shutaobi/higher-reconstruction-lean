import HigherReconstruction.DiagonalBRTVActualFrobeniusPositiveSuspensionFunctor31
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! The existing ordinary stable-CM category is preadditive on its
actual stable quotient groups. The actual positive suspension is
additive: the sum of two lifts is the lift of the sum on these same
rows. This does not supply a negative shift or distinguished triangles. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM
open _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

variable {R : Type} [CommRing R] [IsLocalRing R] {d : ℕ} {A B C : CMObj R d}
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualOrdinaryStableCM_add_comp31
    (x x' : StableHom R A.val.M B.val.M) (y : StableHom R B.val.M C.val.M) :
    stableCompAfter31 (x+x') y = stableCompAfter31 x y + stableCompAfter31 x' y := by
  let N := nulls R A.val.M B.val.M
  let P₀ := nulls R A.val.M C.val.M
  obtain ⟨f,rfl⟩ := N.mkQ_surjective x
  obtain ⟨g,rfl⟩ := N.mkQ_surjective x'
  obtain ⟨h,rfl⟩ := (nulls R B.val.M C.val.M).mkQ_surjective y
  have hh : h.comp (f+g) = h.comp f + h.comp g :=
    LinearMap.ext fun z => h.map_add (f z) (g z)
  calc
    _ = stableCompAfter31 (N.mkQ (f+g)) ((nulls R B.val.M C.val.M).mkQ h) :=
      congrArg (fun z : StableHom R A.val.M B.val.M =>
        stableCompAfter31 z ((nulls R B.val.M C.val.M).mkQ h)) (map_add N.mkQ f g).symm
    _ = P₀.mkQ (h.comp (f+g)) := stableCompAfter_mkQ31 (f+g) h
    _ = P₀.mkQ (h.comp f + h.comp g) := congrArg P₀.mkQ hh
    _ = P₀.mkQ (h.comp f) + P₀.mkQ (h.comp g) := map_add P₀.mkQ (h.comp f) (h.comp g)
    _ = _ := congrArg₂ (fun a b : StableHom R A.val.M C.val.M => a+b)
      (stableCompAfter_mkQ31 f h).symm (stableCompAfter_mkQ31 g h).symm

def actualOrdinaryStableCMPreadditive31 (R : Type) [CommRing R] [IsLocalRing R] (d : ℕ) :
    letI := actualOrdinaryStableCMCategory31 R d
    Preadditive (CMObj R d) := by
  letI := actualOrdinaryStableCMCategory31 R d
  refine {
    homGroup := fun A B => inferInstanceAs (AddCommGroup (StableHom R A.val.M B.val.M))
    add_comp := ?_
    comp_add := ?_ }
  · intro A B C x x' y
    exact actualOrdinaryStableCM_add_comp31 (A:=A) (B:=B) (C:=C) x x' y
  · intro A B C x y y'
    let a : StableHom R A.val.M B.val.M := x
    let b : StableHom R B.val.M C.val.M := y
    let b' : StableHom R B.val.M C.val.M := y'
    let L : StableHom R B.val.M C.val.M →ₗ[R] StableHom R A.val.M C.val.M :=
      stableCompAfterLinear31 (P:=C.val.M) a
    exact map_add L b b'

theorem actualFrobeniusChosenSuspensionMap_add31
    (E : ActualFrobeniusProjectiveRow31 A) (H : ActualFrobeniusProjectiveRow31 B)
    (x y : StableHom R A.val.M B.val.M) :
    actualFrobeniusChosenSuspensionMap31 E H (x+y) =
      actualFrobeniusChosenSuspensionMap31 E H x + actualFrobeniusChosenSuspensionMap31 E H y := by
  let N := nulls R A.val.M B.val.M
  let P₀ := nulls R E.S.val.M H.S.val.M
  obtain ⟨f,rfl⟩ := N.mkQ_surjective x
  obtain ⟨g,rfl⟩ := N.mkQ_surjective y
  obtain ⟨u₁,v₁,hu₁,hv₁⟩ := actualFrobeniusChosenSuspension_liftExists31 E H f
  obtain ⟨u₂,v₂,hu₂,hv₂⟩ := actualFrobeniusChosenSuspension_liftExists31 E H g
  have hu (z : A.val.M) : (u₁+u₂) (E.row.i z) = H.row.i ((f+g) z) :=
    (congrArg₂ (fun a b : H.J.val.M => a+b) (hu₁ z) (hu₂ z)).trans
      (map_add H.row.i (f z) (g z)).symm
  have hv (z : E.J.val.M) : (v₁+v₂) (E.row.p z) = H.row.p ((u₁+u₂) z) :=
    (congrArg₂ (fun a b : H.S.val.M => a+b) (hv₁ z) (hv₂ z)).trans
      (map_add H.row.p (u₁ z) (u₂ z)).symm
  have hf := actualFrobeniusChosenSuspensionMap_mkQ31 E H f u₁ v₁ hu₁ hv₁
  have hg := actualFrobeniusChosenSuspensionMap_mkQ31 E H g u₂ v₂ hu₂ hv₂
  calc
    _ = actualFrobeniusChosenSuspensionMap31 E H (N.mkQ (f+g)) :=
      congrArg (actualFrobeniusChosenSuspensionMap31 E H) (map_add N.mkQ f g).symm
    _ = P₀.mkQ (v₁+v₂) :=
      actualFrobeniusChosenSuspensionMap_mkQ31 E H (f+g) (u₁+u₂) (v₁+v₂) hu hv
    _ = P₀.mkQ v₁ + P₀.mkQ v₂ := map_add P₀.mkQ v₁ v₂
    _ = _ := congrArg₂ (fun a b : StableHom R E.S.val.M H.S.val.M => a+b) hf.symm hg.symm

variable {k I : Type} [Field k] [Fintype I] [Algebra k R] {F : P k I} (s : Fibre k R F)

theorem actualOrdinaryStableCMPositiveSuspension_additive31 (aAff : Affine F)
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) :
    letI := actualOrdinaryStableCMCategory31 R d
    letI := actualOrdinaryStableCMPreadditive31 R d
    (actualOrdinaryStableCMPositiveSuspensionFunctor31 s aAff hcard hBase).Additive := by
  letI := actualOrdinaryStableCMCategory31 R d
  letI := actualOrdinaryStableCMPreadditive31 R d
  refine { map_add := ?_ }
  intro X Y f g
  exact actualFrobeniusChosenSuspensionMap_add31
    (actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase X)
    (actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase Y) f g

#print axioms actualOrdinaryStableCM_add_comp31
#print axioms actualOrdinaryStableCMPreadditive31
#print axioms actualFrobeniusChosenSuspensionMap_add31
#print axioms actualOrdinaryStableCMPositiveSuspension_additive31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
