import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftHomotopyRoster21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalFaceSectors21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftVerticalSector21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftHorizontalSector21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftInheritedMiddle21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftInheritedRightSeam21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftInheritedBSector21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftInheritedRightOuterAll21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftInheritedRightD21

/-! The true unilateral left homotopy, on the original ordinary
exterior-total direct sum: D H_L + H_L D = 1 - pi_L. Both degree
transports are explicit. Each ordered face is evaluated once; the
local identities are used only after splitting the evaluated sum.
This is not D²=0, a right homotopy, or a quasi-isomorphism claim. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open scoped Classical DirectSum

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalLeftHomotopy_groupedFaces21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    {V : Type h} [AddCommMonoid V] (eval : NativeKellerMixedBarExteriorTotalFace21 F a b n i → V) :
    let inside := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    ((nativeKellerMixedBarExteriorTotalFaces21 F a b n i).map eval).sum =
    (eval (nativeKellerMixedBarExteriorTotalLeftD21 F a b n i)+
      ((nativeKellerMixedBarExteriorTotalAUnaryFaces21 F a b n i).map eval).sum)+
    ((nativeKellerMixedBarExteriorTotalLeftHorizontalFaces21 F a b n i).map eval).sum+
    eval (inside (nativeKellerMixedInternalFaceMiddleD21 F i.inner))+
    (((nativeKellerMixedRightSeamFaces21 F i.inner).map inside).map eval).sum+
    ((nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b n i).map eval).sum+
    ((nativeKellerMixedBarExteriorTotalBMergeFaces21 F a b n i).map eval).sum+
    ((nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i).map eval).sum+
    eval (nativeKellerMixedBarExteriorTotalRightD21 F a b n i) := by
  intro inside
  rw [nativeKellerMixedBarExteriorTotalFaces_sum_sectors21 F a b n i eval]
  simp only [nativeKellerMixedBarExteriorTotalAUnaryFaces21,nativeKellerMixedBarExteriorTotalLeftHorizontalFaces21,
    nativeKellerMixedBarExteriorTotalBUnaryFaces21,nativeKellerMixedBarExteriorTotalBMergeFaces21,
    List.map_append,List.sum_append,List.map_map]
  ac_rfl

private theorem totalLeftHomotopy_assemble21 {V : Type h} [AddCommMonoid V]
    {v₁ v₀ u₁ u₀ m₁ m₀ s₁ s₀ a₁ a₀ c₁ c₀ o₁ o₀ d₁ d₀ z : V}
    (hv : v₁+v₀=0) (hu : u₁+u₀=z) (hm : m₁+m₀=0) (hs : s₁+s₀=0)
    (ha : a₁+a₀=0) (hc : c₁+c₀=0) (ho : o₁+o₀=0) (hd : d₁+d₀=0) :
    (v₁+u₁+m₁+s₁+a₁+c₁+o₁+d₁)+(v₀+u₀+m₀+s₀+a₀+c₀+o₀+d₀)=z := by
  calc
    _ = (v₁+v₀)+(u₁+u₀)+(m₁+m₀)+(s₁+s₀)+(a₁+a₀)+(c₁+c₀)+(o₁+o₀)+(d₁+d₀) := by ac_rfl
    _ = _ := by simp only [hv,hu,hm,hs,ha,hc,ho,hd,zero_add,add_zero]

theorem nativeKellerMixedBarExteriorTotalLeftHomotopy_put21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let c₁ := nativeKellerMixedBarExteriorTotalGradeCast21 F a b (show (n-1)+1=n from by omega)
    let c₂ := nativeKellerMixedBarExteriorTotalGradeCast21 F a b (show (n+1)-1=n from by omega)
    let q := nativeKellerMixedBarExteriorTotalPut21 F a b n i x
    c₁ (nativeKellerMixedBarExteriorTotalD21 F a b (n-1)
      (nativeKellerMixedBarExteriorTotalLeftExtra21 F a b n q))+
    c₂ (nativeKellerMixedBarExteriorTotalLeftExtra21 F a b (n+1)
      (nativeKellerMixedBarExteriorTotalD21 F a b n q)) =
      q-nativeKellerMixedBarExteriorTotalLeftProject21 F a b n q := by
  intro c₁ c₂ q
  let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
  let s := nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner i.leftDegree i.rightDegree
  let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
    nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
      (f.linear (s x))
  let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
    let K := f.target
    let K' := nativeKellerMixedBarExteriorLeftExtraIndex21 a K
    nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
      (nativeKellerMixedBarExteriorLeftExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
  have hA := totalLeftHomotopy_groupedFaces21 F a b (n-1) iH evalAfter
  have hB := totalLeftHomotopy_groupedFaces21 F a b n i evalBefore
  have hV := nativeKellerMixedBarExteriorTotalLeftVerticalSector_extra21 F a b n i x
  have hH := nativeKellerMixedBarExteriorTotalLeftHorizontalSector_extra21 F a b n i x
  have hM := nativeKellerMixedBarExteriorTotalLeftInheritedMiddle_extra21 F a b n i x
  have hS := nativeKellerMixedBarExteriorTotalLeftInheritedRightSeam_extra21 F a b n i x
  have hTail := nativeKellerMixedBarExteriorTotalLeftInheritedBSector_extra21 F a b n i x
  have hO := nativeKellerMixedBarExteriorTotalLeftInheritedRightOuter_extra21 F a b n i x
  have hD := nativeKellerMixedBarExteriorTotalLeftInheritedRightD_extra21 F a b n i x
  have hs := totalLeftHomotopy_assemble21 hV hH hM hS hTail.1 hTail.2 hO hD
  let r₁ := ((nativeKellerMixedBarExteriorTotalFaces21 F a b (n-1) iH).map evalAfter).sum
  let r₀ := ((nativeKellerMixedBarExteriorTotalFaces21 F a b n i).map evalBefore).sum
  have hr : r₁+r₀=q-nativeKellerMixedBarExteriorTotalLeftProject21 F a b n q :=
    (congrArg₂ (fun x y => x+y) hA hB).trans hs
  exact (nativeKellerMixedBarExteriorTotalLeftHomotopy_put_roster21 F a b n i x).trans hr

theorem nativeKellerMixedBarExteriorTotalLeftHomotopy21 (n : ℤ) :
    let c₁ := nativeKellerMixedBarExteriorTotalGradeCast21 F a b (show (n-1)+1=n from by omega)
    let c₂ := nativeKellerMixedBarExteriorTotalGradeCast21 F a b (show (n+1)-1=n from by omega)
    let H := nativeKellerMixedBarExteriorTotalLeftExtra21 F a b n
    let H' := nativeKellerMixedBarExteriorTotalLeftExtra21 F a b (n+1)
    let D := nativeKellerMixedBarExteriorTotalD21 F a b n
    let D' := nativeKellerMixedBarExteriorTotalD21 F a b (n-1)
    c₁.comp (D'.comp H)+c₂.comp (H'.comp D) =
      LinearMap.id-nativeKellerMixedBarExteriorTotalLeftProject21 F a b n := by
  intro c₁ c₂ H H' D D'
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  exact nativeKellerMixedBarExteriorTotalLeftHomotopy_put21 F a b n i x

#print axioms nativeKellerMixedBarExteriorTotalLeftHomotopy_put21
#print axioms nativeKellerMixedBarExteriorTotalLeftHomotopy21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
