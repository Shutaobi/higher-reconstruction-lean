import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalFirstAMergeOccurrence21

/-! Both actual first-merge successors of the two overlapping pure
A horizontal faces. Their positions are read on the respective
native targets, retaining the target exterior prefix and its first
unary. The resulting second slots do not require either signed
cancellation to have been established. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem pureAA_headMergeFullSlot21
    {n : ℤ} {b₀ : T} {a₀ a₁ a₂ : S} (I : NativeGraphKellerIndex21 b₀ a₀)
    (j p q r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (nativeGraphKellerIndexPrepend21 a₂ p (nativeGraphKellerIndexPrepend21 a₁ q I)) j r=n) :
    let J := nativeGraphKellerIndexPrepend21 a₁ q I
    let K := nativeGraphKellerIndexPrepend21 a₂ p J
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,K,j,r,e⟩
    let U := nativeKellerMixedInternalFaceFromA21 F K (nativeKellerBarSideUnaryHead21 L (z:=a₂) J.aPrefix 0 p)
    let H := nativeKellerMixedInternalFaceFromA21 F K
      (nativeKellerBarSideMergeHead21 L (a₁:=a₁) (a₂:=a₂) I.aPrefix 0 p q)
    let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    ∃ pre post : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i),
      pre=(nativeKellerMixedBarExteriorTotalLeftD21 F a b n i ::
        nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i)++[lift U] ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b n i=pre++(lift H::post) := by
  intro J K i U H lift
  let lo := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i ::
    nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i
  let ro := nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i ++
    [nativeKellerMixedBarExteriorTotalRightD21 F a b n i]
  let inside := nativeKellerMixedBarExteriorTotalInteriorFaces21 F a b n i
  have hi : inside=lift U::lift H::inside.tail.tail :=
    nativeKellerMixedBarExteriorTotalInteriorFaces_firstAUnaryMerge21 F a b (a₂:=a₁) (a₃:=a₂) I j p q r e
  refine ⟨lo++[lift U],inside.tail.tail++ro,rfl,?_⟩
  calc
    nativeKellerMixedBarExteriorTotalFaces21 F a b n i=lo++(inside++ro) := by
      simp only [nativeKellerMixedBarExteriorTotalFaces21,lo,inside,ro,List.cons_append,List.append_assoc]
    _ = lo++((lift U::lift H::inside.tail.tail)++ro) := congrArg (fun fs => lo++(fs++ro)) hi
    _ = _ := by simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem nativeKellerMixedBarExteriorTotalD2_firstTwoAAMerge_successor_slots21
    {n : ℤ} {b₀ : T} {a₀ a₁ a₂ a₃ : S}
    (I : NativeGraphKellerIndex21 b₀ a₀) (j p q s r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (nativeGraphKellerIndexPrepend21 a₃ p (nativeGraphKellerIndexPrepend21 a₂ q
        (nativeGraphKellerIndexPrepend21 a₁ s I))) j r=n) :
    let T₁ := nativeGraphKellerIndexPrepend21 a₁ s I
    let T₂ := nativeGraphKellerIndexPrepend21 a₂ q T₁
    let J := nativeGraphKellerIndexPrepend21 a₃ p T₂
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₃,J,j,r,e⟩
    let H₀ := nativeKellerMixedInternalFaceFromA21 F J
      (nativeKellerBarSideMergeHead21 L (a₂:=a₃) T₁.aPrefix 0 p q)
    let H₁ := nativeKellerMixedInternalFaceFromA21 F J (nativeKellerBarSideFacePrepend21 L (z:=a₃) p
      (nativeKellerBarSideMergeHead21 L (a₂:=a₂) I.aPrefix (0+(p-1)) q s))
    let f₀ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i H₀
    let f₁ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i H₁
    let G₀ := nativeKellerMixedInternalFaceFromA21 F H₀.target
      (nativeKellerBarSideMergeHead21 L (a₂:=a₃) I.aPrefix 0 (p+q) s)
    let G₁ := nativeKellerMixedInternalFaceFromA21 F H₁.target
      (nativeKellerBarSideMergeHead21 L (a₂:=a₃) I.aPrefix 0 p (q+s))
    let g₀ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f₀.target G₀
    let g₁ := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f₁.target G₁
    ∃ (pre₀ post₀ : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f₀.target))
      (pre₁ post₁ : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f₁.target)),
      pre₀.length=(nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n+1) f₀.target).length+2 ∧
      pre₁.length=(nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n+1) f₁.target).length+2 ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f₀.target=pre₀++(g₀::post₀) ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f₁.target=pre₁++(g₁::post₁) := by
  intro T₁ T₂ J i H₀ H₁ f₀ f₁ G₀ G₁ g₀ g₁
  let e₀ : nativeKellerMixedBarExteriorDegree21
      (nativeGraphKellerIndexPrepend21 a₃ (p+q) (nativeGraphKellerIndexPrepend21 a₁ s I)) j r=n+1 :=
    f₀.target.total
  let e₁ : nativeKellerMixedBarExteriorDegree21
      (nativeGraphKellerIndexPrepend21 a₃ p (nativeGraphKellerIndexPrepend21 a₂ (q+s) I)) j r=n+1 :=
    f₁.target.total
  obtain ⟨pre₀,post₀,hp₀,h₀⟩ := pureAA_headMergeFullSlot21 F a b (a₁:=a₁) (a₂:=a₃) I j (p+q) s r e₀
  obtain ⟨pre₁,post₁,hp₁,h₁⟩ := pureAA_headMergeFullSlot21 F a b (a₁:=a₂) (a₂:=a₃) I j p (q+s) r e₁
  refine ⟨pre₀,post₀,pre₁,post₁,?_,?_,h₀,h₁⟩
  · rw [hp₀,List.length_append,List.length_cons,List.length_singleton]
    let l₀ := (nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n+1) f₀.target).length
    change (l₀+1)+1=l₀+2
    exact Nat.add_assoc l₀ 1 1
  · rw [hp₁,List.length_append,List.length_cons,List.length_singleton]
    let l₁ := (nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n+1) f₁.target).length
    change (l₁+1)+1=l₁+2
    exact Nat.add_assoc l₁ 1 1

#print axioms nativeKellerMixedBarExteriorTotalD2_firstTwoAAMerge_successor_slots21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
