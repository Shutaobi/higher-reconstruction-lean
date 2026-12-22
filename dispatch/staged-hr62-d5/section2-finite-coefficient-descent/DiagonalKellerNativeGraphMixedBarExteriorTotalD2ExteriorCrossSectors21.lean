import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD2SectorSelector21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftUnaryRightOuterD2Cross21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightUnaryLeftOuterD2Cross21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalOuterProductsD2Cross21

/-! Lift just the three actual cross-end pairs involving products
to the original five-sector selector, including the empty roster
cases. A left product removes the first A arrow; a right product
uses the literal last-B view. They are not interior faces. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalD2Exterior_firstNil21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) (s t : NativeKellerMixedBarExteriorD2Sector21)
    (hs : nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b n i s=[]) :
    nativeKellerMixedBarExteriorTotalD2SectorValue21 F a b n i x s t=0 := by
  unfold nativeKellerMixedBarExteriorTotalD2SectorValue21
  rw [hs]

private theorem totalD2Exterior_firstSingle21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) (s t : NativeKellerMixedBarExteriorD2Sector21)
    (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
    (hs : nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b n i s=[f]) :
    nativeKellerMixedBarExteriorTotalD2SectorValue21 F a b n i x s t =
      ((nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b (n+1) f.target t).map
        (fun g => nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x))).sum := by
  let read := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
    ((nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b (n+1) f.target t).map
      (fun g => nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x))).sum
  exact (congrArg (fun ls => (ls.map read).sum) hs).trans (add_zero (read f))

private theorem totalD2Exterior_singleThenNil21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) (s t : NativeKellerMixedBarExteriorD2Sector21)
    (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
    (hs : nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b n i s=[f])
    (ht : nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b (n+1) f.target t=[]) :
    nativeKellerMixedBarExteriorTotalD2SectorValue21 F a b n i x s t=0 :=
  (totalD2Exterior_firstSingle21 F a b n i x s t f hs).trans
    (congrArg (fun ls => (ls.map (fun g => nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x))).sum) ht)

private theorem totalD2Exterior_singlePair21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) (s t : NativeKellerMixedBarExteriorD2Sector21)
    (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
    (g : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f.target)
    (hs : nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b n i s=[f])
    (ht : nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b (n+1) f.target t=[g]) :
    nativeKellerMixedBarExteriorTotalD2SectorValue21 F a b n i x s t =
      nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x) := by
  let read := fun g : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f.target =>
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x)
  exact (totalD2Exterior_firstSingle21 F a b n i x s t f hs).trans
    ((congrArg (fun ls => (ls.map read).sum) ht).trans (add_zero (read g)))

theorem nativeKellerMixedBarExteriorTotalD2RightProductLeftUnary_zero21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalD2SectorValue21 F a b n i x .rightProduct .leftUnary+
      nativeKellerMixedBarExteriorTotalD2SectorValue21 F a b n i x .leftUnary .rightProduct=0 := by
  rcases i with ⟨b₀,a₁,⟨c,d,v,m,u⟩,j,r,e⟩
  have last : NativeHochLastView21 b₀ u := nativeHochLastView21 u
  cases last with
  | nil =>
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₀,v,m,.nil b₀⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₁,I,j,r,e⟩
    let fL := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i
    exact (congrArg₂ (fun y z => y+z)
      (totalD2Exterior_firstNil21 F a b n i x .rightProduct .leftUnary rfl)
      (totalD2Exterior_singleThenNil21 F a b n i x .leftUnary .rightProduct fL rfl rfl)).trans (zero_add _)
  | last u p =>
    let I : NativeGraphKellerIndex21 _ a₁ := ⟨c,_,v,m,u⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₁,nativeKellerMixedAppendLastB21 I b₀ p,j,r,e⟩
    let fL := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i
    let fR := nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b I b₀ j p r e
    let fRL := nativeKellerMixedBarExteriorTotalLeftD21 F a b (n+1) fR.target
    let fLR := nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b I b₀ (j+1) p r fL.target.total
    have h₀ : nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b n i .rightProduct=[fR] :=
      nativeKellerMixedBarExteriorTotalRightOuterFaces_append21 F a b I b₀ j p r e
    have h₁ : nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b (n+1) fL.target .rightProduct=[fLR] :=
      nativeKellerMixedBarExteriorTotalRightOuterFaces_append21 F a b I b₀ (j+1) p r fL.target.total
    exact (congrArg₂ (fun y z => y+z)
      (totalD2Exterior_singlePair21 F a b n i x .rightProduct .leftUnary fR fRL h₀ rfl)
      (totalD2Exterior_singlePair21 F a b n i x .leftUnary .rightProduct fL fLR rfl h₁)).trans
      (LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalLeftUnaryRightOuter_cross21 F a b I j p r e) x)

theorem nativeKellerMixedBarExteriorTotalD2RightUnaryLeftProduct_zero21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalD2SectorValue21 F a b n i x .rightUnary .leftProduct+
      nativeKellerMixedBarExteriorTotalD2SectorValue21 F a b n i x .leftProduct .rightUnary=0 := by
  rcases i with ⟨b₀,a₂,⟨c,d,v,m,u⟩,j,r,e⟩
  cases v with
  | nil =>
    let I : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₂,d,.nil a₂,m,u⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,I,j,r,e⟩
    let fR := nativeKellerMixedBarExteriorTotalRightD21 F a b n i
    exact (congrArg₂ (fun y z => y+z)
      (totalD2Exterior_singleThenNil21 F a b n i x .rightUnary .leftProduct fR rfl rfl)
      (totalD2Exterior_firstNil21 F a b n i x .leftProduct .rightUnary rfl)).trans (zero_add _)
  | @cons a₁ a₂ p v =>
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,d,v,m,u⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,nativeGraphKellerIndexPrepend21 a₂ p I,j,r,e⟩
    let fL := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j p r e
    let fR := nativeKellerMixedBarExteriorTotalRightD21 F a b n i
    let fLR := nativeKellerMixedBarExteriorTotalRightD21 F a b (n+1) fL.target
    let fRL := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j p (r+1) fR.target.total
    have h₀ : nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b n i .leftProduct=[fL] :=
      nativeKellerMixedBarExteriorTotalLeftOuterFaces_prepend21 F a b (a₂:=a₂) I j p r e
    have h₁ : nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b (n+1) fR.target .leftProduct=[fRL] :=
      nativeKellerMixedBarExteriorTotalLeftOuterFaces_prepend21 F a b (a₂:=a₂) I j p (r+1) fR.target.total
    exact (congrArg₂ (fun y z => y+z)
      (totalD2Exterior_singlePair21 F a b n i x .rightUnary .leftProduct fR fRL rfl h₁)
      (totalD2Exterior_singlePair21 F a b n i x .leftProduct .rightUnary fL fLR h₀ rfl)).trans
      (LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalRightUnaryLeftOuter_cross21 F a b (a₂:=a₂) I j p r e) x)

theorem nativeKellerMixedBarExteriorTotalD2OppositeProducts_zero21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalD2SectorValue21 F a b n i x .leftProduct .rightProduct+
      nativeKellerMixedBarExteriorTotalD2SectorValue21 F a b n i x .rightProduct .leftProduct=0 := by
  rcases i with ⟨b₀,a₂,⟨c,d,v,m,u⟩,j,r,e⟩
  cases v with
  | nil =>
    have last : NativeHochLastView21 b₀ u := nativeHochLastView21 u
    cases last with
    | nil =>
      let I : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₂,b₀,.nil a₂,m,.nil b₀⟩
      let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,I,j,r,e⟩
      exact (congrArg₂ (fun y z => y+z)
        (totalD2Exterior_firstNil21 F a b n i x .leftProduct .rightProduct rfl)
        (totalD2Exterior_firstNil21 F a b n i x .rightProduct .leftProduct rfl)).trans (zero_add _)
    | last u q =>
      let I : NativeGraphKellerIndex21 _ a₂ := ⟨a₂,_,.nil a₂,m,u⟩
      let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,nativeKellerMixedAppendLastB21 I b₀ q,j,r,e⟩
      let fR := nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b I b₀ j q r e
      have hR : nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b n i .rightProduct=[fR] :=
        nativeKellerMixedBarExteriorTotalRightOuterFaces_append21 F a b I b₀ j q r e
      exact (congrArg₂ (fun y z => y+z)
        (totalD2Exterior_firstNil21 F a b n i x .leftProduct .rightProduct rfl)
        (totalD2Exterior_singleThenNil21 F a b n i x .rightProduct .leftProduct fR hR rfl)).trans (zero_add _)
  | @cons a₁ a₂ p v =>
    have last : NativeHochLastView21 b₀ u := nativeHochLastView21 u
    cases last with
    | nil =>
      let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₀,v,m,.nil b₀⟩
      let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,nativeGraphKellerIndexPrepend21 a₂ p I,j,r,e⟩
      let fL := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j p r e
      have hL : nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b n i .leftProduct=[fL] :=
        nativeKellerMixedBarExteriorTotalLeftOuterFaces_prepend21 F a b (a₂:=a₂) I j p r e
      exact (congrArg₂ (fun y z => y+z)
        (totalD2Exterior_singleThenNil21 F a b n i x .leftProduct .rightProduct fL hL rfl)
        (totalD2Exterior_firstNil21 F a b n i x .rightProduct .leftProduct rfl)).trans (zero_add _)
    | last u q =>
      let I : NativeGraphKellerIndex21 _ a₁ := ⟨c,_,v,m,u⟩
      let I_A := nativeGraphKellerIndexPrepend21 a₂ p I
      let I_B := nativeKellerMixedAppendLastB21 I b₀ q
      let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,nativeGraphKellerIndexPrepend21 a₂ p I_B,j,r,e⟩
      let fL := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I_B j p r e
      let fR := nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b I_A b₀ j q r e
      let fLR := nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b I b₀ (j+p) q r fL.target.total
      let fRL := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j p (q+r) fR.target.total
      have hL : nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b n i .leftProduct=[fL] :=
        nativeKellerMixedBarExteriorTotalLeftOuterFaces_prepend21 F a b (a₂:=a₂) I_B j p r e
      have hR : nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b n i .rightProduct=[fR] :=
        nativeKellerMixedBarExteriorTotalRightOuterFaces_append21 F a b I_A b₀ j q r e
      have hLR : nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b (n+1) fL.target .rightProduct=[fLR] :=
        nativeKellerMixedBarExteriorTotalRightOuterFaces_append21 F a b I b₀ (j+p) q r fL.target.total
      have hRL : nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b (n+1) fR.target .leftProduct=[fRL] :=
        nativeKellerMixedBarExteriorTotalLeftOuterFaces_prepend21 F a b (a₂:=a₂) I j p (q+r) fR.target.total
      exact (congrArg₂ (fun y z => y+z)
        (totalD2Exterior_singlePair21 F a b n i x .leftProduct .rightProduct fL fLR hL hLR)
        (totalD2Exterior_singlePair21 F a b n i x .rightProduct .leftProduct fR fRL hR hRL)).trans
        (LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalOuterProducts_cross21 F a b (a₂:=a₂) I j p q r e) x)

#print axioms nativeKellerMixedBarExteriorTotalD2RightProductLeftUnary_zero21
#print axioms nativeKellerMixedBarExteriorTotalD2RightUnaryLeftProduct_zero21
#print axioms nativeKellerMixedBarExteriorTotalD2OppositeProducts_zero21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
