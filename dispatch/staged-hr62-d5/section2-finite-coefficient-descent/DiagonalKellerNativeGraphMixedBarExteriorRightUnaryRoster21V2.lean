import HigherReconstruction.DiagonalKellerNativeGraphMixedRightUnaryRosterInside21

/-! The signed right vertical cancellation for the actual last unary
roster entry, rather than only its split realization. The sign retains
the original external degree and all degrees before the new last slot. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorRightRosterInsertedD21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b r) j 0 →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b (r+1)) j 0 :=
  let O := (L.hom a₁ a).X j
  let R := (M.hom b b).X 0
  TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (TensorProduct.map (nativeKellerMixedRightUnaryRosterInside21 F b I
      (j+(nativeHochDeg31 I.aPrefix+I.middleDegree)) r) (LinearMap.id : R →ₗ[k] R))

private theorem nativeKellerRightUnaryRoster_outerLiftNeg21 {O U V R : Type*}
    [AddCommGroup O] [Module k O] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup R] [Module k R] (f : U →ₗ[k] V) :
    TensorProduct.map (LinearMap.id : O →ₗ[k] O) (TensorProduct.map (-f) (LinearMap.id : R →ₗ[k] R)) =
      -(TensorProduct.map (LinearMap.id : O →ₗ[k] O) (TensorProduct.map f (LinearMap.id : R →ₗ[k] R))) := by
  apply TensorProduct.ext'
  intro o z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x e =>
    simp only [TensorProduct.map_tmul,LinearMap.id_apply,LinearMap.neg_apply,
      TensorProduct.neg_tmul,TensorProduct.tmul_neg]
  | add z₀ z₁ ih₀ ih₁ =>
    rw [TensorProduct.tmul_add]
    let idO : O →ₗ[k] O := LinearMap.id
    let idR : R →ₗ[k] R := LinearMap.id
    let lhs := TensorProduct.map idO (TensorProduct.map (-f) idR)
    let rhs := -(TensorProduct.map idO (TensorProduct.map f idR))
    change lhs ((o ⊗ₜ[k] z₀)+(o ⊗ₜ[k] z₁)) = rhs ((o ⊗ₜ[k] z₀)+(o ⊗ₜ[k] z₁))
    exact (map_add lhs _ _).trans ((congrArg₂ (·+·) ih₀ ih₁).trans (map_add rhs _ _).symm)

theorem nativeKellerMixedBarExteriorRightRosterInsertedD_eq21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    nativeKellerMixedBarExteriorRightRosterInsertedD21 F a b I j r =
      nativeKellerMixedBarExteriorRightInsertedD21 F a b I j r := by
  let O := (L.hom a₁ a).X j
  let R := (M.hom b b).X 0
  let idO : O →ₗ[k] O := LinearMap.id
  let idR : R →ₗ[k] R := LinearMap.id
  let d := j+(nativeHochDeg31 I.aPrefix+I.middleDegree)
  let σ := j+nativeGraphKellerCellOutDegree21 I 0
  let orig := nativeKellerMixedRightUnaryRosterInside21 F b I d r
  let raw := nativeKellerMixedRightRawInsertedDInside21 F b I r
  have hσ : d+nativeHochDeg31 I.bSuffix=σ := by
    change (j+(nativeHochDeg31 I.aPrefix+I.middleDegree))+nativeHochDeg31 I.bSuffix =
      j+((nativeHochDeg31 I.aPrefix+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0)
    omega
  have h : orig=-(twist σ raw) :=
    (nativeKellerMixedRightUnaryRosterInside_eq21 F b I d r).trans
      (congrArg (fun i : ℤ => -(twist i raw)) hσ)
  change TensorProduct.map idO (TensorProduct.map orig idR) =
    -(twist σ (TensorProduct.map idO (TensorProduct.map raw idR)))
  calc
    _ = TensorProduct.map idO (TensorProduct.map (-(twist σ raw)) idR) :=
      congrArg (fun f => TensorProduct.map idO (TensorProduct.map f idR)) h
    _ = _ := by
      by_cases hσ' : σ%2=0
      · simp only [twist,if_pos hσ']
        exact nativeKellerRightUnaryRoster_outerLiftNeg21 (O:=(L.hom a₁ a).X j) (R:=(M.hom b b).X 0) raw
      · simp only [twist,if_neg hσ',neg_neg]

theorem nativeKellerMixedBarExteriorRightRosterInsertedD_extra21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    (nativeKellerMixedBarExteriorRightRosterInsertedD21 F a b I j r).comp
      (nativeKellerMixedBarExteriorRightExtra21 F a b I j r) =
    -((nativeKellerMixedBarExteriorRightExtra21 F a b I j (r+1)).comp
      (nativeKellerMixedBarExteriorRightOutsideD21 F a b I j r)) := by
  let s := nativeKellerMixedBarExteriorRightExtra21 F a b I j r
  exact (congrArg (fun f => f.comp s) (nativeKellerMixedBarExteriorRightRosterInsertedD_eq21 F a b I j r)).trans
    (nativeKellerMixedBarExteriorRightInsertedD_extra21 F a b I j r)

#print axioms nativeKellerMixedBarExteriorRightRosterInsertedD21
#print axioms nativeKellerMixedBarExteriorRightRosterInsertedD_eq21
#print axioms nativeKellerMixedBarExteriorRightRosterInsertedD_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
