import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21
import HigherReconstruction.DiagonalKellerNativeHochBarSideAddPhase21

/-! Cancellation of one inherited original A-side face against
the left exterior product, for every length and every original
A-face slot. The headed word carries the tail phase p−1, whereas
multiplying off the head raises exterior phase j to j+p. Both
orders return the same inside target, same P_F and same B slots. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalLeftInherited_twistApply21 {X Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (d : ℤ) (f : X →ₗ[k] Y) (x : X) : (twist d f) x=twist d (f x) := by
  by_cases h : d%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply]

private theorem totalLeftInherited_evalPhases21 {X Y Z : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]
    (d e : ℤ) (f : X →ₗ[k] Y) (g : Y →ₗ[k] Z) (x : X) :
    (twist d g) ((twist e f) x)=twist (d+e) (g (f x)) := by
  calc
    _ = twist d (g ((twist e f) x)) := totalLeftInherited_twistApply21 d g ((twist e f) x)
    _ = twist d (g (twist e (f x))) :=
      congrArg (fun y => twist d (g y)) (totalLeftInherited_twistApply21 e f x)
    _ = twist d (twist e (g (f x))) := congrArg (twist d) (twist_map g e (f x))
    _ = _ := (DiagonalRight.twist_sum d e (g (f x))).symm

theorem nativeKellerMixedBarExteriorTotalLeftOuterInheritedA_cross21 {n : ℤ} {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (nativeGraphKellerIndexPrepend21 a₂ p I) j r=n)
    (A : NativeKellerBarSideFace21 L I.aPrefix) :
    let K := nativeGraphKellerIndexPrepend21 a₂ p I
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,K,j,r,e⟩
    let U := nativeKellerMixedInternalFaceFromA21 F I A
    let V := nativeKellerMixedInternalFaceFromA21 F K
      (nativeKellerBarSideFacePrepend21 L (z:=a₂) p (nativeKellerBarSideFaceTwist21 L (p-1) A))
    let fO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j p r e
    let fA := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i V
    let fOA := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fO.target U
    let fAO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) U.target j p r fA.target.total
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fOA).comp fO.linear+
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fAO).comp fA.linear=0 := by
  intro K i U V fO fA fOA fAO
  let H := nativeKellerBarSideFacePrepend21 L (z:=a₂) p (nativeKellerBarSideFaceTwist21 L (p-1) A)
  let C := nativeKellerMixedBarExteriorCarryInside21 F a b I U (j+p) r
  let B' := nativeKellerMixedBarExteriorCarryInside21 F a b K V j r
  let f := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)
  let g := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) U.target r (rfl : j+p=j+p)
  let P := NativeKellerMixedBarMiddleRight21 F I
  let R := (M.hom b b₀).X r
  let hP : P →ₗ[k] P := LinearMap.id
  let hR : R →ₗ[k] R := LinearMap.id
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o aT z bT y x
  rcases aT with ⟨h,v⟩
  let X := nativeHochPureTensor31 (L:=L) I.aPrefix v
  let Z : P := z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix bT
  let μ := L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+p=j+p) o h
  let X' := A.linear X
  let A' := nativeHochTensor31 L A.target
  let pack : A' →ₗ[k] NativeKellerMixedBarExteriorCell21 F a b U.target (j+p) r :=
    (TensorProduct.mk k ((L.hom a₁ a).X (j+p)) ((A' ⊗[k] P) ⊗[k] R) μ).comp
      (((TensorProduct.mk k (A' ⊗[k] P) R).flip y).comp ((TensorProduct.mk k A' P).flip Z))
  let w := pack X'
  have hf : f x=μ ⊗ₜ[k] ((X ⊗ₜ[k] Z) ⊗ₜ[k] y) :=
    nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂) I r (rfl : j+p=j+p) o h X Z y
  have hC : C (μ ⊗ₜ[k] ((X ⊗ₜ[k] Z) ⊗ₜ[k] y))=w :=
    nativeKellerMixedBarExteriorTailMap_pure21 F a b I U.target (j+p) A.linear hP hR μ X Z y
  have hH : H.linear (h ⊗ₜ[k] X)=h ⊗ₜ[k] twist (p-1) X' :=
    (nativeKellerBarSideFacePrepend_pure21 L (z:=a₂) (nativeKellerBarSideFaceTwist21 L (p-1) A) h v).trans
      (congrArg (fun x' => h ⊗ₜ[k] x') (totalLeftInherited_twistApply21 (p-1) A.linear X))
  have hb : B' x=o ⊗ₜ[k] (((h ⊗ₜ[k] twist (p-1) X') ⊗ₜ[k] Z) ⊗ₜ[k] y) :=
    (nativeKellerMixedBarExteriorTailMap_pure21 F a b K V.target j H.linear hP hR o (h ⊗ₜ[k] X) Z y).trans
      (congrArg (fun z => o ⊗ₜ[k] ((z ⊗ₜ[k] Z) ⊗ₜ[k] y)) hH)
  have hg : g (o ⊗ₜ[k] (((h ⊗ₜ[k] twist (p-1) X') ⊗ₜ[k] Z) ⊗ₜ[k] y))=pack (twist (p-1) X') :=
    nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂) U.target r
      (rfl : j+p=j+p) o h (twist (p-1) X') Z y
  have hOA : fOA.linear (fO.linear x)=twist ((j+p)+j) w :=
    (totalLeftInherited_evalPhases21 (j+p) j f C x).trans
      (congrArg (twist ((j+p)+j)) ((congrArg C hf).trans hC))
  have hAO : fAO.linear (fA.linear x)=twist ((j+j)+(p-1)) w := by
    change (twist j g) ((twist j B') x)=_
    calc
      _ = twist (j+j) (g (B' x)) := totalLeftInherited_evalPhases21 j j B' g x
      _ = twist (j+j) (pack (twist (p-1) X')) := congrArg (twist (j+j)) ((congrArg g hb).trans hg)
      _ = twist (j+j) (twist (p-1) w) := congrArg (twist (j+j)) (twist_map pack (p-1) X')
      _ = _ := (DiagonalRight.twist_sum (j+j) (p-1) w).symm
  let d := (j+j)+(p-1)
  have hd : (j+p)+j=d+1 := by dsimp [d]; omega
  have ho : fOA.linear (fO.linear x)= -(fAO.linear (fA.linear x)) := by
    calc
      _ = twist ((j+p)+j) w := hOA
      _ = twist (d+1) w := congrArg (fun q : ℤ => twist q w) hd
      _ = -(twist d w) := by rw [twist_succ]
      _ = _ := congrArg Neg.neg hAO.symm
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b ((n+1)+1) fAO.target
  let z₀ := fAO.linear (fA.linear x)
  change put (fOA.linear (fO.linear x))+put z₀=0
  calc
    _ = put (-z₀)+put z₀ := congrArg (fun z => put z+put z₀) ho
    _ = -(put z₀)+put z₀ := congrArg (fun z => z+put z₀) (map_neg put z₀)
    _ = _ := neg_add_cancel _

#print axioms nativeKellerMixedBarExteriorTotalLeftOuterInheritedA_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
