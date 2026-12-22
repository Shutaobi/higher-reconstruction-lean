import HigherReconstruction.DiagonalBRTVActualFrobeniusChosenSuspensionStable31

/-! The positive suspension map on the actual stable quotient, for fixed
chosen Frobenius rows. It is evaluated using the original linear lift,
and the strict representative law proves its readback, identity and
composition. This is not a shift structure or a triangle assertion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

variable {R : Type} [CommRing R] [IsLocalRing R] {d : ℕ} {A B C : CMObj R d}
variable (E : ActualFrobeniusProjectiveRow31 A) (H : ActualFrobeniusProjectiveRow31 B)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private def actualFrobeniusChosenSuspensionQuotientMap31 (f : A.val.M →ₗ[R] B.val.M) :
    E.S.val.M →ₗ[R] H.S.val.M :=
  Classical.choose (Classical.choose_spec (actualFrobeniusChosenSuspension_liftExists31 E H f))

def actualFrobeniusChosenSuspensionMap31 (x : StableHom R A.val.M B.val.M) :
    StableHom R E.S.val.M H.S.val.M :=
  let N := nulls R A.val.M B.val.M
  let f := Classical.choose (N.mkQ_surjective x)
  (nulls R E.S.val.M H.S.val.M).mkQ (actualFrobeniusChosenSuspensionQuotientMap31 E H f)

theorem actualFrobeniusChosenSuspensionMap_mkQ31
    (f : A.val.M →ₗ[R] B.val.M) (u : E.J.val.M →ₗ[R] H.J.val.M)
    (v : E.S.val.M →ₗ[R] H.S.val.M)
    (hu : ∀ x, u (E.row.i x) = H.row.i (f x))
    (hv : ∀ y, v (E.row.p y) = H.row.p (u y)) :
    actualFrobeniusChosenSuspensionMap31 E H ((nulls R A.val.M B.val.M).mkQ f) =
      (nulls R E.S.val.M H.S.val.M).mkQ v := by
  let N := nulls R A.val.M B.val.M
  let f₀ := Classical.choose (N.mkQ_surjective (N.mkQ f))
  let hL := actualFrobeniusChosenSuspension_liftExists31 E H f₀
  let u₀ := Classical.choose hL
  let v₀ := Classical.choose (Classical.choose_spec hL)
  have h₀ : (∀ x, u₀ (E.row.i x) = H.row.i (f₀ x)) ∧
      (∀ y, v₀ (E.row.p y) = H.row.p (u₀ y)) :=
    Classical.choose_spec (Classical.choose_spec hL)
  have hf₀ : N.mkQ f₀ = N.mkQ f := Classical.choose_spec (N.mkQ_surjective (N.mkQ f))
  exact actualFrobeniusChosenSuspension_classEq31 E H f₀ f u₀ u v₀ v
    h₀.1 hu h₀.2 hv hf₀

theorem actualFrobeniusChosenSuspensionMap_id31 :
    actualFrobeniusChosenSuspensionMap31 E E ((nulls R A.val.M A.val.M).mkQ LinearMap.id) =
      (nulls R E.S.val.M E.S.val.M).mkQ LinearMap.id :=
  actualFrobeniusChosenSuspensionMap_mkQ31 E E LinearMap.id LinearMap.id LinearMap.id
    (fun _ => rfl) (fun _ => rfl)

theorem actualFrobeniusChosenSuspensionMap_comp31
    (K : ActualFrobeniusProjectiveRow31 C)
    (x : StableHom R A.val.M B.val.M) (y : StableHom R B.val.M C.val.M) :
    actualFrobeniusChosenSuspensionMap31 E K (stableCompAfter31 x y) =
      stableCompAfter31 (actualFrobeniusChosenSuspensionMap31 E H x)
        (actualFrobeniusChosenSuspensionMap31 H K y) := by
  obtain ⟨f,rfl⟩ := (nulls R A.val.M B.val.M).mkQ_surjective x
  obtain ⟨g,rfl⟩ := (nulls R B.val.M C.val.M).mkQ_surjective y
  obtain ⟨u₁,v₁,hu₁,hv₁⟩ := actualFrobeniusChosenSuspension_liftExists31 E H f
  obtain ⟨u₂,v₂,hu₂,hv₂⟩ := actualFrobeniusChosenSuspension_liftExists31 H K g
  have hu (z : A.val.M) : (u₂.comp u₁) (E.row.i z) = K.row.i ((g.comp f) z) :=
    (congrArg (fun w : H.J.val.M => u₂ w) (hu₁ z)).trans (hu₂ (f z))
  have hv (z : E.J.val.M) : (v₂.comp v₁) (E.row.p z) = K.row.p ((u₂.comp u₁) z) :=
    (congrArg (fun w : H.S.val.M => v₂ w) (hv₁ z)).trans (hv₂ (u₁ z))
  have hf := actualFrobeniusChosenSuspensionMap_mkQ31 E H f u₁ v₁ hu₁ hv₁
  have hg := actualFrobeniusChosenSuspensionMap_mkQ31 H K g u₂ v₂ hu₂ hv₂
  calc
    _ = actualFrobeniusChosenSuspensionMap31 E K ((nulls R A.val.M C.val.M).mkQ (g.comp f)) :=
      congrArg (actualFrobeniusChosenSuspensionMap31 E K) (stableCompAfter_mkQ31 f g)
    _ = (nulls R E.S.val.M K.S.val.M).mkQ (v₂.comp v₁) :=
      actualFrobeniusChosenSuspensionMap_mkQ31 E K (g.comp f) (u₂.comp u₁) (v₂.comp v₁) hu hv
    _ = stableCompAfter31 ((nulls R E.S.val.M H.S.val.M).mkQ v₁)
        ((nulls R H.S.val.M K.S.val.M).mkQ v₂) := (stableCompAfter_mkQ31 v₁ v₂).symm
    _ = _ := congrArg₂ (fun a : StableHom R E.S.val.M H.S.val.M =>
      fun b : StableHom R H.S.val.M K.S.val.M => stableCompAfter31 a b) hf.symm hg.symm

#print axioms actualFrobeniusChosenSuspensionMap31
#print axioms actualFrobeniusChosenSuspensionMap_mkQ31
#print axioms actualFrobeniusChosenSuspensionMap_id31
#print axioms actualFrobeniusChosenSuspensionMap_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
