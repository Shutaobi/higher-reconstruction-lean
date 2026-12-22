import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightHomotopyRoster21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalFaceSectors21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightInheritedLeftD21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightInheritedLeftOuter21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightInheritedASector21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightInheritedLeftSeam21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightHorizontalSector21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightBUnaryCancel21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightExtraSites21

/-! The actual unilateral right homotopy on the literal exterior
total: D H_R + H_R D = 1 - pi_R. All terms use the same original
ordinary graded direct sum and the actual total face roster.
No square-zero or quasi-isomorphism is inferred here. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open scoped Classical DirectSum

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalRightHomotopy_groupedFaces21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    {V : Type h} [AddCommMonoid V] (eval : NativeKellerMixedBarExteriorTotalFace21 F a b n i → V) :
    let inside := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    let liftA := fun A : NativeKellerBarSideFace21 L i.inner.aPrefix =>
      inside (nativeKellerMixedInternalFaceFromA21 F i.inner A)
    ((nativeKellerMixedBarExteriorTotalFaces21 F a b n i).map eval).sum =
      eval (nativeKellerMixedBarExteriorTotalLeftD21 F a b n i)+
      ((nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i).map eval).sum+
      (((nativeKellerBarSideUnaryFaces21 L i.inner.aPrefix 0).map liftA).map eval).sum+
      (((nativeKellerBarSideMergeFaces21 L i.inner.aPrefix 0).map liftA).map eval).sum+
      (((nativeKellerMixedLeftSeamFaces21 F i.inner).map inside).map eval).sum+
      eval (inside (nativeKellerMixedInternalFaceMiddleD21 F i.inner))+
      ((nativeKellerMixedBarExteriorTotalRightHorizontalFaces21 F a b n i).map eval).sum+
      ((nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b n i).map eval).sum+
      eval (nativeKellerMixedBarExteriorTotalRightD21 F a b n i) := by
  intro inside liftA
  rw [nativeKellerMixedBarExteriorTotalFaces_sum_sectors21 F a b n i eval]
  simp only [nativeKellerMixedBarExteriorTotalRightHorizontalFaces21,
    nativeKellerMixedBarExteriorTotalBUnaryFaces21,nativeKellerMixedBarExteriorTotalBMergeFaces21,
    List.map_append,List.sum_append,List.map_map]
  ac_rfl

private theorem totalRightHomotopy_assemble21 {V : Type h} [AddCommMonoid V]
    {d₁ d₀ o₁ o₀ u₁ u₀ a₁ a₀ l₁ l₀ m₁ m₀ h₁ h₀ b₁ b₀ r₁ r₀ z : V}
    (hd : d₁+d₀=0) (ho : o₁+o₀=0) (hu : u₁+u₀=0) (ha : a₁+a₀=0)
    (hl : l₁+l₀=0) (hm : m₁+m₀=0) (hh : h₁+h₀=z) (hb : b₁+b₀+r₀=0) (hr : r₁=0) :
    (d₁+o₁+u₁+a₁+l₁+m₁+h₁+b₁+r₁)+(d₀+o₀+u₀+a₀+l₀+m₀+h₀+b₀+r₀)=z := by
  calc
    _ = (d₁+d₀)+(o₁+o₀)+(u₁+u₀)+(a₁+a₀)+(l₁+l₀)+(m₁+m₀)+(h₁+h₀)+(b₁+b₀+r₀)+r₁ := by ac_rfl
    _ = _ := by simp only [hd,ho,hu,ha,hl,hm,hh,hb,hr,zero_add,add_zero]

theorem nativeKellerMixedBarExteriorTotalRightHomotopy_put21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let c₁ := nativeKellerMixedBarExteriorTotalGradeCast21 F a b (show (n-1)+1=n from by omega)
    let c₂ := nativeKellerMixedBarExteriorTotalGradeCast21 F a b (show (n+1)-1=n from by omega)
    let q := nativeKellerMixedBarExteriorTotalPut21 F a b n i x
    c₁ (nativeKellerMixedBarExteriorTotalD21 F a b (n-1)
      (nativeKellerMixedBarExteriorTotalRightExtra21 F a b n q))+
    c₂ (nativeKellerMixedBarExteriorTotalRightExtra21 F a b (n+1)
      (nativeKellerMixedBarExteriorTotalD21 F a b n q)) =
      q-nativeKellerMixedBarExteriorTotalRightProject21 F a b n q := by
  intro c₁ c₂ q
  let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
  let s := nativeKellerMixedBarExteriorRightExtra21 F a b i.inner i.leftDegree i.rightDegree
  let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
    nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
      (f.linear (s x))
  let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
    let K := f.target
    let K' := nativeKellerMixedBarExteriorRightExtraIndex21 b K
    nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
      (nativeKellerMixedBarExteriorRightExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
  let r₁ := ((nativeKellerMixedBarExteriorTotalFaces21 F a b (n-1) iH).map evalAfter).sum
  let r₀ := ((nativeKellerMixedBarExteriorTotalFaces21 F a b n i).map evalBefore).sum
  have h₁ := totalRightHomotopy_groupedFaces21 F a b (n-1) iH evalAfter
  have h₀ := totalRightHomotopy_groupedFaces21 F a b n i evalBefore
  have hD := nativeKellerMixedBarExteriorTotalRightInheritedLeftD_extra21 F a b n i x
  have hO := nativeKellerMixedBarExteriorTotalRightInheritedLeftOuter_extra21 F a b n i x
  have hA := nativeKellerMixedBarExteriorTotalRightInheritedASector_extra21 F a b n i x
  have hL := nativeKellerMixedBarExteriorTotalRightInheritedLeftSeam_extra21 F a b n i x
  have hM := nativeKellerMixedBarExteriorTotalRightInheritedMiddle_extra21 F a b n i x
  have hH := nativeKellerMixedBarExteriorTotalRightHorizontalSector_extra21 F a b n i x
  have hB := nativeKellerMixedBarExteriorTotalRightBUnary_cancel21 F a b n i x
  have hR := nativeKellerMixedBarExteriorTotalRightNewOutsideD_extra_zero21 F a b n i x
  have hs := totalRightHomotopy_assemble21 hD hO hA.1 hA.2 hL hM hH hB hR
  have h : r₁+r₀=q-nativeKellerMixedBarExteriorTotalRightProject21 F a b n q :=
    (congrArg₂ (fun x y => x+y) h₁ h₀).trans hs
  exact (nativeKellerMixedBarExteriorTotalRightHomotopy_put_roster21 F a b n i x).trans h

theorem nativeKellerMixedBarExteriorTotalRightHomotopy21 (n : ℤ) :
    let c₁ := nativeKellerMixedBarExteriorTotalGradeCast21 F a b (show (n-1)+1=n from by omega)
    let c₂ := nativeKellerMixedBarExteriorTotalGradeCast21 F a b (show (n+1)-1=n from by omega)
    let H := nativeKellerMixedBarExteriorTotalRightExtra21 F a b n
    let H' := nativeKellerMixedBarExteriorTotalRightExtra21 F a b (n+1)
    let D := nativeKellerMixedBarExteriorTotalD21 F a b n
    let D' := nativeKellerMixedBarExteriorTotalD21 F a b (n-1)
    c₁.comp (D'.comp H)+c₂.comp (H'.comp D) =
      LinearMap.id-nativeKellerMixedBarExteriorTotalRightProject21 F a b n := by
  intro c₁ c₂ H H' D D'
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  exact nativeKellerMixedBarExteriorTotalRightHomotopy_put21 F a b n i x

#print axioms nativeKellerMixedBarExteriorTotalRightHomotopy_put21
#print axioms nativeKellerMixedBarExteriorTotalRightHomotopy21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
