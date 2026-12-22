import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! The unary used by the first A/head Leibniz cancellation is
literally the first occurrence of the original interior roster
on a head-A cell. The tail removes just that occurrence. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalHeadAUnary_firstInterleave21 {X : Type*} (x : X) (xs ys zs : List X) :
    ∃ ts, nativeKellerOrderedInterleave21 (x::xs) ys++zs=x::ts := by
  cases ys with
  | nil => exact ⟨xs++zs,rfl⟩
  | cons y ys => exact ⟨(y::nativeKellerOrderedInterleave21 xs ys)++zs,rfl⟩

theorem nativeKellerMixedBarExteriorTotalInteriorFaces_firstAUnary21 {n : ℤ} {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (nativeGraphKellerIndexPrepend21 a₂ p I) j r=n) :
    let J := nativeGraphKellerIndexPrepend21 a₂ p I
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,J,j,r,e⟩
    let U := nativeKellerMixedInternalFaceFromA21 F J (nativeKellerBarSideUnaryHead21 L (z:=a₂) I.aPrefix 0 p)
    let fU := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let faces := nativeKellerMixedBarExteriorTotalInteriorFaces21 F a b n i
    faces = fU :: faces.tail := by
  intro J i U fU faces
  let liftA := nativeKellerMixedInternalFaceFromA21 F J
  let liftB := nativeKellerMixedInternalFaceFromB21 F J
  let au := (nativeKellerBarSideUnaryFaces21 L J.aPrefix 0).map liftA
  let ax := ((nativeKellerBarSideMergeFaces21 L J.aPrefix 0).map liftA)++nativeKellerMixedLeftSeamFaces21 F J
  let d := nativeHochDeg31 J.aPrefix+J.middleDegree
  let bu := (nativeKellerBarSideUnaryFaces21 M J.bSuffix d).map liftB
  let bm := (nativeKellerBarSideMergeFaces21 M J.bSuffix d).map liftB
  let rest := nativeKellerMixedInternalFaceMiddleD21 F J ::
    (nativeKellerMixedRightSeamFaces21 F J++nativeKellerOrderedInterleave21 bu bm)
  let auTail := ((nativeKellerBarSideUnaryFaces21 L I.aPrefix (0+(p-1))).map
    (nativeKellerBarSideFacePrepend21 L (z:=a₂) p)).map liftA
  have hAU : au=U::auTail := by
    change ((nativeKellerBarSideUnaryFaces21 L (.cons (z:=a₂) p I.aPrefix) 0).map liftA)=U::auTail
    rw [nativeKellerBarSideUnaryFaces_cons21,List.map_cons]
  have hInner : ∃ ts, nativeKellerMixedInternalFaces21 F J=U::ts := by
    change ∃ ts, nativeKellerOrderedInterleave21 au ax++rest=U::ts
    rw [hAU]
    exact totalHeadAUnary_firstInterleave21 U auTail ax rest
  obtain ⟨ts,hts⟩ := hInner
  let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
  have h : faces=fU::(ts.map lift) := congrArg (fun ls => ls.map lift) hts
  exact h.trans (congrArg (List.cons fU) (congrArg List.tail h).symm)

#print axioms nativeKellerMixedBarExteriorTotalInteriorFaces_firstAUnary21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
