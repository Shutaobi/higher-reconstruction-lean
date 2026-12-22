import HigherReconstruction.DiagonalKellerNativeHochBarSideFirstTwoOverlap21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalPureFacePartition21

/-! The actual 9992 first-list window for the two overlapping pure A
merges. The two intervening unary occurrences remain exactly where
they were. The prefix is precisely the old left exterior list. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalFaces_firstTwoAAMerge_overlap21
    {n : ℤ} {b₀ : T} {a₀ a₁ a₂ a₃ : S}
    (I : NativeGraphKellerIndex21 b₀ a₀) (j p q s r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (nativeGraphKellerIndexPrepend21 a₃ p (nativeGraphKellerIndexPrepend21 a₂ q
        (nativeGraphKellerIndexPrepend21 a₁ s I))) j r=n) :
    let T₁ := nativeGraphKellerIndexPrepend21 a₁ s I
    let T₂ := nativeGraphKellerIndexPrepend21 a₂ q T₁
    let J := nativeGraphKellerIndexPrepend21 a₃ p T₂
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₃,J,j,r,e⟩
    let liftA := nativeKellerMixedInternalFaceFromA21 F J
    let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    let U₀ := liftA (nativeKellerBarSideUnaryHead21 L (z:=a₃) T₂.aPrefix 0 p)
    let H₀ := liftA (nativeKellerBarSideMergeHead21 L (a₂:=a₃) T₁.aPrefix 0 p q)
    let U₁ := liftA (nativeKellerBarSideFacePrepend21 L (z:=a₃) p
      (nativeKellerBarSideUnaryHead21 L (z:=a₂) T₁.aPrefix (0+(p-1)) q))
    let H₁ := liftA (nativeKellerBarSideFacePrepend21 L (z:=a₃) p
      (nativeKellerBarSideMergeHead21 L (a₂:=a₂) I.aPrefix (0+(p-1)) q s))
    let before := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i ::
      nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i
    ∃ tail, nativeKellerMixedBarExteriorTotalFaces21 F a b n i =
      before++(lift U₀::lift H₀::lift U₁::lift H₁::tail) := by
  intro T₁ T₂ J i liftA lift U₀ H₀ U₁ H₁ before
  let au := (nativeKellerBarSideUnaryFaces21 L J.aPrefix 0).map liftA
  let am := (nativeKellerBarSideMergeFaces21 L J.aPrefix 0).map liftA
  let aPure := nativeKellerOrderedInterleave21 au am
  obtain ⟨us,hu⟩ := nativeKellerBarSideUnaryFaces_firstTwo21 L (a₁:=a₂) (a₂:=a₃) T₁.aPrefix 0 p q
  obtain ⟨hs,hh⟩ := nativeKellerBarSideMergeFaces_firstTwoOverlap21 L (a₁:=a₁) (a₂:=a₂) (a₃:=a₃)
    I.aPrefix 0 p q s
  let tailU := us.map liftA
  let tailH := hs.map liftA
  have hU : au=U₀::U₁::tailU := by
    simpa only [List.map_cons] using congrArg (List.map liftA) hu
  have hH : am=H₀::H₁::tailH := by
    simpa only [List.map_cons] using congrArg (List.map liftA) hh
  let tailA := nativeKellerOrderedInterleave21 tailU tailH
  have hA : aPure=U₀::H₀::U₁::H₁::tailA :=
    congrArg₂ nativeKellerOrderedInterleave21 hU hH
  let liftB := nativeKellerMixedInternalFaceFromB21 F J
  let dB := nativeHochDeg31 J.aPrefix+J.middleDegree
  let bPure := nativeKellerOrderedInterleave21
    ((nativeKellerBarSideUnaryFaces21 M J.bSuffix dB).map liftB)
    ((nativeKellerBarSideMergeFaces21 M J.bSuffix dB).map liftB)
  let leftSeam := nativeKellerMixedLeftSeamFaces21 F J
  let P := nativeKellerMixedInternalFaceMiddleD21 F J
  let rightSeam := nativeKellerMixedRightSeamFaces21 F J
  let after := nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i ++
    [nativeKellerMixedBarExteriorTotalRightD21 F a b n i]
  let tailOther := leftSeam.map lift ++ [lift P] ++ rightSeam.map lift ++ bPure.map lift ++ after
  have hPartition : nativeKellerMixedBarExteriorTotalFaces21 F a b n i =
      before ++ aPure.map lift ++ leftSeam.map lift ++ [lift P] ++ rightSeam.map lift ++ bPure.map lift ++ after :=
    nativeKellerMixedBarExteriorTotalFaces_pureAndSeamPartition21 F a b n i
  have hFull : nativeKellerMixedBarExteriorTotalFaces21 F a b n i=before++(aPure.map lift++tailOther) := by
    simpa only [tailOther,List.append_assoc] using hPartition
  have hLift : aPure.map lift=lift U₀::lift H₀::lift U₁::lift H₁::tailA.map lift := by
    simpa only [List.map_cons] using congrArg (List.map lift) hA
  refine ⟨tailA.map lift++tailOther,hFull.trans ?_⟩
  exact (congrArg (fun fs => before++(fs++tailOther)) hLift).trans (by simp only [List.cons_append])

#print axioms nativeKellerMixedBarExteriorTotalFaces_firstTwoAAMerge_overlap21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
