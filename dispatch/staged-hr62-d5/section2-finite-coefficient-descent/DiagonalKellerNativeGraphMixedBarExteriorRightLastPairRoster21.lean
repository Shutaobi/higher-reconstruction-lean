import HigherReconstruction.DiagonalKellerNativeGraphMixedRightLastPairRoster21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightLastPairExtra21

/-! Final occurrence-level right last-pair identity: the face in
the original nested B roster equals the signed LastBSplit map,
and thus opposes the signed old exterior followed by insertion.
This is one selected original horizontal pair, not all faces. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorRightRosterLastPair21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 (nativeKellerMixedAppendLastB21 I b₀ p) b r) j 0 →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b (p+r)) j 0 :=
  let O := (L.hom a₁ a).X j
  let R := (M.hom b b).X 0
  TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (TensorProduct.map
      (nativeKellerMixedRightLastPairRosterInside21 F b I b₀ (j+(nativeHochDeg31 I.aPrefix+I.middleDegree)) p r)
      (LinearMap.id : R →ₗ[k] R))

private theorem nativeKellerMixedRightRosterLastPair_twistLift21 {O U V R : Type*}
    [AddCommGroup O] [Module k O] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup R] [Module k R] (d : ℤ) (f : U →ₗ[k] V) :
    TensorProduct.map (LinearMap.id : O →ₗ[k] O) (TensorProduct.map (twist d f) (LinearMap.id : R →ₗ[k] R)) =
      twist d (TensorProduct.map (LinearMap.id : O →ₗ[k] O) (TensorProduct.map f (LinearMap.id : R →ₗ[k] R))) := by
  by_cases e : d%2=0
  · simp only [twist,if_pos e]
  · simp only [twist,if_neg e]
    let idO : O →ₗ[k] O := LinearMap.id
    let idR : R →ₗ[k] R := LinearMap.id
    let lhs := TensorProduct.map idO (TensorProduct.map (-f) idR)
    let raw := TensorProduct.map idO (TensorProduct.map f idR)
    let rhs := -raw
    change lhs=rhs
    apply TensorProduct.ext'
    intro o z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x r =>
      let pack := (TensorProduct.mk k O (V ⊗[k] R) o).comp ((TensorProduct.mk k V R).flip r)
      have hl : lhs (o ⊗ₜ[k] (x ⊗ₜ[k] r))=pack (-(f x)) :=
        (TensorProduct.map_tmul idO (TensorProduct.map (-f) idR) o (x ⊗ₜ[k] r)).trans
          (congrArg (fun q => o ⊗ₜ[k] q) (TensorProduct.map_tmul (-f) idR x r))
      have hr : raw (o ⊗ₜ[k] (x ⊗ₜ[k] r))=pack (f x) :=
        (TensorProduct.map_tmul idO (TensorProduct.map f idR) o (x ⊗ₜ[k] r)).trans
          (congrArg (fun q => o ⊗ₜ[k] q) (TensorProduct.map_tmul f idR x r))
      exact hl.trans ((map_neg pack (f x)).trans (congrArg Neg.neg hr.symm))
    | add z₀ z₁ ih₀ ih₁ =>
      rw [TensorProduct.tmul_add]
      exact (map_add lhs _ _).trans ((congrArg₂ (·+·) ih₀ ih₁).trans (map_add rhs _ _).symm)

theorem nativeKellerMixedBarExteriorRightRosterLastPair_eq21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p r : ℤ) :
    nativeKellerMixedBarExteriorRightRosterLastPair21 F a b I b₀ j p r =
      nativeKellerMixedBarExteriorRightSignedLastPair21 F a b I b₀ j p r := by
  let O := (L.hom a₁ a).X j
  let R := (M.hom b b).X 0
  let idO : O →ₗ[k] O := LinearMap.id
  let idR : R →ₗ[k] R := LinearMap.id
  let d := j+(nativeHochDeg31 I.aPrefix+I.middleDegree)
  let σ := j+nativeGraphKellerCellOutDegree21 (nativeKellerMixedAppendLastB21 I b₀ p) 0
  let raw := nativeKellerMixedRightLastPairInside21 F b I b₀ p r
  let orig := nativeKellerMixedRightLastPairRosterInside21 F b I b₀ d p r
  have hσ : σ=d+nativeHochDeg31 I.bSuffix+(p-1) := nativeKellerMixedBarExteriorRightLastPair_phase21 I b₀ j p
  have h : orig=twist σ raw :=
    (nativeKellerMixedRightLastPairRosterInside_eq21 F b I b₀ d p r).trans
      (congrArg (fun i : ℤ => twist i raw) hσ.symm)
  change TensorProduct.map idO (TensorProduct.map orig idR)=twist σ (TensorProduct.map idO (TensorProduct.map raw idR))
  exact (congrArg (fun f => TensorProduct.map idO (TensorProduct.map f idR)) h).trans
    (nativeKellerMixedRightRosterLastPair_twistLift21 σ raw)

theorem nativeKellerMixedBarExteriorRightRosterLastPair_extra21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p r : ℤ) :
    let J := nativeKellerMixedAppendLastB21 I b₀ p
    (nativeKellerMixedBarExteriorRightRosterLastPair21 F a b I b₀ j p r).comp
      (nativeKellerMixedBarExteriorRightExtra21 F a b J j r) =
    -((nativeKellerMixedBarExteriorRightExtra21 F a b I j (p+r)).comp
      (nativeKellerMixedBarExteriorRightSignedOuter21 F a b I b₀ j (rfl : p+r=p+r))) := by
  intro J
  let s := nativeKellerMixedBarExteriorRightExtra21 F a b J j r
  exact (congrArg (fun f => f.comp s) (nativeKellerMixedBarExteriorRightRosterLastPair_eq21 F a b I b₀ j p r)).trans
    (nativeKellerMixedBarExteriorRightLastPair_extra21 F a b I b₀ j p r)

#print axioms nativeKellerMixedBarExteriorRightRosterLastPair21
#print axioms nativeKellerMixedBarExteriorRightRosterLastPair_eq21
#print axioms nativeKellerMixedBarExteriorRightRosterLastPair_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
