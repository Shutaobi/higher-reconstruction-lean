import HigherReconstruction.DiagonalKellerNativeHochBarSidePairSites21
import HigherReconstruction.DiagonalKellerNativeHochBarSideUnaryFaces21

/-! The two overlapping pure horizontal faces on the original first
three letters are the first two pair occurrences, not merely members.
Their original rows in the interleave are U₀,H₀,U₁,H₁. Both facts
hold on the exact native shape with an arbitrary suffix and phase. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe u v w
variable {k : Type u} [Field k] {S : Type w}

theorem nativeKellerSidePairSites_firstTwoOverlap21 {x a₀ a₁ a₂ a₃ : S}
    (s : NativeHochShape31 S x a₀) (p q r : ℤ) :
    let S₁ := NativeHochShape31.cons (z:=a₁) r s
    let S₂ := NativeHochShape31.cons (z:=a₂) q S₁
    let S₃ := NativeHochShape31.cons (z:=a₃) p S₂
    let H₀ : NativeKellerSidePairSite21 S₃ := .head S₁ p q
    let H₁ : NativeKellerSidePairSite21 S₃ := .tail p (.head s q r)
    ∃ tail, nativeKellerSidePairSites21 S₃=H₀::H₁::tail := by
  intro S₁ S₂ S₃ H₀ H₁
  let tail := ((nativeKellerSidePairSites21 S₁).map (NativeKellerSidePairSite21.tail (z:=a₂) q)).map
    (NativeKellerSidePairSite21.tail (z:=a₃) p)
  exact ⟨tail,rfl⟩

theorem nativeKellerBarSideMergeFaces_firstTwoOverlap21 (N : Table.{u,max u v,w} k S)
    {x a₀ a₁ a₂ a₃ : S} (s : NativeHochShape31 S x a₀) (d p q r : ℤ) :
    let S₁ := NativeHochShape31.cons (z:=a₁) r s
    let S₂ := NativeHochShape31.cons (z:=a₂) q S₁
    let S₃ := NativeHochShape31.cons (z:=a₃) p S₂
    let H₀ := nativeKellerBarSideMergeHead21 N (a₂:=a₃) S₁ d p q
    let H₁ := nativeKellerBarSideFacePrepend21 N (z:=a₃) p
      (nativeKellerBarSideMergeHead21 N (a₂:=a₂) s (d+(p-1)) q r)
    ∃ tail, nativeKellerBarSideMergeFaces21 N S₃ d=H₀::H₁::tail := by
  intro S₁ S₂ S₃ H₀ H₁
  obtain ⟨tail,ht⟩ := nativeKellerSidePairSites_firstTwoOverlap21
    (a₁:=a₁) (a₂:=a₂) (a₃:=a₃) s p q r
  let project := fun site : NativeKellerSidePairSite21 S₃ => nativeKellerSidePairFace21 N site d
  have hmap : (nativeKellerSidePairSites21 S₃).map project=H₀::H₁::tail.map project := by
    simpa only [List.map_cons] using congrArg (List.map project) ht
  exact ⟨tail.map project,(nativeKellerSidePairSites_faces21 N S₃ d).symm.trans hmap⟩

theorem nativeKellerBarSideUnaryFaces_firstTwo21 (N : Table.{u,max u v,w} k S)
    {x a₀ a₁ a₂ : S} (s : NativeHochShape31 S x a₀) (d p q : ℤ) :
    let S₁ := NativeHochShape31.cons (z:=a₁) q s
    let S₂ := NativeHochShape31.cons (z:=a₂) p S₁
    let U₀ := nativeKellerBarSideUnaryHead21 N (z:=a₂) S₁ d p
    let U₁ := nativeKellerBarSideFacePrepend21 N (z:=a₂) p
      (nativeKellerBarSideUnaryHead21 N (z:=a₁) s (d+(p-1)) q)
    ∃ tail, nativeKellerBarSideUnaryFaces21 N S₂ d=U₀::U₁::tail := by
  intro S₁ S₂ U₀ U₁
  let tail := ((nativeKellerBarSideUnaryFaces21 N s (d+(p-1)+(q-1))).map
    (nativeKellerBarSideFacePrepend21 N (z:=a₁) q)).map (nativeKellerBarSideFacePrepend21 N (z:=a₂) p)
  refine ⟨tail,?_⟩
  rw [show nativeKellerBarSideUnaryFaces21 N S₂ d =
    U₀::((nativeKellerBarSideUnaryFaces21 N S₁ (d+(p-1))).map
      (nativeKellerBarSideFacePrepend21 N (z:=a₂) p)) from
    nativeKellerBarSideUnaryFaces_cons21 N (z:=a₂) S₁ d p]
  rw [show nativeKellerBarSideUnaryFaces21 N S₁ (d+(p-1)) =
    nativeKellerBarSideUnaryHead21 N (z:=a₁) s (d+(p-1)) q ::
      ((nativeKellerBarSideUnaryFaces21 N s (d+(p-1)+(q-1))).map
        (nativeKellerBarSideFacePrepend21 N (z:=a₁) q)) from
    nativeKellerBarSideUnaryFaces_cons21 N (z:=a₁) s (d+(p-1)) q,List.map_cons]

#print axioms nativeKellerSidePairSites_firstTwoOverlap21
#print axioms nativeKellerBarSideMergeFaces_firstTwoOverlap21
#print axioms nativeKellerBarSideUnaryFaces_firstTwo21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
