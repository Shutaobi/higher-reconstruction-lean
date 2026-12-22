import HigherReconstruction.PaperJoins.Sec025COSOrdinaryMuActualObjectDegreeChains
import HigherReconstruction.PaperJoins.Sec025COSOriginalPositivePathBarChain

/-! Positive tensor bases over all genuine object/ordinary-degree shapes,
for one pair of endpoints. There are no empty words or formal labels in
an empty Hom slot. The last-object constraint precedes the Sigma fiber. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
variable {A O : Type}

abbrev ActualCOSPositiveShape21 (j : O) :=
  {d : (O × ℤ) × List (O × ℤ) // physicalChainEnd21 d.1.1 d.2 = j}

abbrev ActualCOSIndexedTensorBasis21 (H : Incidence A O) (g : A → ℤ) (i j : O) :=
  Σ d : ActualCOSPositiveShape21 j, physicalChainTuple21 H g i d.val.1.1 d.val.1.2 d.val.2

private theorem slotMark21 {H : Incidence A O} {g : A → ℤ} {i t : O} {n : ℤ}
    (z : PhysicalSourceSlot21 H g i t n) : (H.target z.val.val,g z.val.val+1) = (t,n) := by
  have deg : g z.val.val = n-1 := z.property
  exact Prod.ext z.val.property.2 (by omega)

private theorem shapeMarks21 (H : Incidence A O) (g : A → ℤ) :
    ∀ (i t : O) (n : ℤ) (s : List (O×ℤ)) (z : physicalChainTuple21 H g i t n s),
      (physicalChainWord21 H g i t n s z).map (fun a => (H.target a,g a+1)) = (t,n)::s
  | _,_,_,[],z => congrArg (fun x : O×ℤ => [x]) (slotMark21 z)
  | _,t,_,(b,q)::s,z => by
    change (H.target z.1.val.val,g z.1.val.val+1) :: _ = _ :: _
    rw [slotMark21 z.1,shapeMarks21 H g t b q s z.2]

private theorem shapeWordInj21 (H : Incidence A O) (g : A → ℤ) :
    ∀ (i t : O) (n : ℤ) (s : List (O×ℤ)), Function.Injective (physicalChainWord21 H g i t n s)
  | _,_,_,[] => by
    intro x y h
    exact Subtype.ext (Subtype.ext (List.cons.inj h).1)
  | _,t,_,(b,q)::s => by
    intro x y h
    obtain ⟨e,f⟩ := List.cons.inj h
    exact Prod.ext (Subtype.ext (Subtype.ext e)) (shapeWordInj21 H g t b q s f)

private theorem shapePath21 (H : Incidence A O) (g : A → ℤ) :
    ∀ (i t : O) (n : ℤ) (s : List (O×ℤ)) (z : physicalChainTuple21 H g i t n s),
      H.Path i (physicalChainEnd21 t s) (physicalChainWord21 H g i t n s z) ∧
      physicalChainWord21 H g i t n s z ≠ []
  | _,_,_,[],z => ⟨.cons z.val.property.1 z.val.property.2 (.nil _),by intro h; cases h⟩
  | _,t,_,(b,q)::s,z => ⟨.cons z.1.val.property.1 z.1.val.property.2
    (shapePath21 H g t b q s z.2).1,by intro h; cases h⟩

def actualCOSPathOfIndexedTensor21 (H : Incidence A O) (g : A → ℤ) {i j : O}
    (z : ActualCOSIndexedTensorBasis21 H g i j) : OriginalPositivePath21 H i j :=
  let d := z.1.val
  let w := physicalChainWord21 H g i d.1.1 d.1.2 d.2 z.2
  let p := shapePath21 H g i d.1.1 d.1.2 d.2 z.2
  ⟨w,(congrArg (fun t => H.Path i t w) z.1.property).mp p.1,p.2⟩

private theorem shapeHead21 {H : Incidence A O} {i j : O} {a : A} {v : List A}
    (p : H.Path i j (a::v)) : H.source a=i ∧ H.Path (H.target a) j v := by
  cases p with | cons s t q => exact ⟨s,t.symm ▸ q⟩

private def realSlot21 (H : Incidence A O) (g : A → ℤ) {i : O} (a : A) (h : H.source a=i) :
    PhysicalSourceSlot21 H g i (H.target a) (g a+1) :=
  ⟨⟨a,h,rfl⟩,by change g a = g a+1-1; omega⟩

private theorem shapePreimage21 (H : Incidence A O) (g : A → ℤ) :
    ∀ (v : List A) (a : A) (i j : O), H.Path i j (a::v) →
      ∃ z : ActualCOSIndexedTensorBasis21 H g i j, (actualCOSPathOfIndexedTensor21 H g z).val = a::v
  | [],a,i,j,p => by
    obtain ⟨hs,hp⟩ := shapeHead21 p
    have e : H.target a = j := by cases hp; rfl
    let d : ActualCOSPositiveShape21 j := ⟨((H.target a,g a+1),[]),e⟩
    exact ⟨⟨d,realSlot21 H g a hs⟩,rfl⟩
  | b::v,a,i,j,p => by
    obtain ⟨hs,hp⟩ := shapeHead21 p
    obtain ⟨⟨⟨⟨⟨t,n⟩,s⟩,he⟩,z⟩,hz⟩ := shapePreimage21 H g v b (H.target a) j hp
    let d : ActualCOSPositiveShape21 j := ⟨((H.target a,g a+1),(t,n)::s),he⟩
    exact ⟨⟨d,(realSlot21 H g a hs,z)⟩,congrArg (List.cons a) hz⟩

/-- The full positive-path basis, not just a retraction for one fixed
degree or one fixed partition into object/degree slots. -/
def actualCOSIndexedTensorBasisEquiv21 (H : Incidence A O) (g : A → ℤ) (i j : O) :
    ActualCOSIndexedTensorBasis21 H g i j ≃ OriginalPositivePath21 H i j := by
  apply Equiv.ofBijective (actualCOSPathOfIndexedTensor21 H g)
  constructor
  · rintro ⟨⟨⟨⟨t,n⟩,s⟩,e⟩,x⟩ ⟨⟨⟨⟨t',n'⟩,s'⟩,e'⟩,y⟩ h
    have hw : physicalChainWord21 H g i t n s x = physicalChainWord21 H g i t' n' s' y :=
      congrArg Subtype.val h
    have hs := (shapeMarks21 H g i t n s x).symm.trans
      ((congrArg (List.map (fun a : A => (H.target a,g a+1))) hw).trans (shapeMarks21 H g i t' n' s' y))
    obtain ⟨hd,ht⟩ := List.cons.inj hs
    obtain ⟨ho,hn⟩ := Prod.mk.inj hd
    subst t'; subst n'; subst s'
    have same := shapeWordInj21 H g i t n s hw
    cases same
    rfl
  · rintro ⟨w,p,ne⟩
    cases w with
    | nil => exact (ne rfl).elim
    | cons a v =>
      obtain ⟨z,h⟩ := shapePreimage21 H g v a i j p
      exact ⟨z,Subtype.ext h⟩

theorem actualCOSIndexedInverse_recoversEveryMark21 (H : Incidence A O) (g : A → ℤ) (i j : O)
    (w : OriginalPositivePath21 H i j) :
    let z := (actualCOSIndexedTensorBasisEquiv21 H g i j).symm w
    w.val.map (fun a => (H.target a,g a+1)) = z.1.val.1 :: z.1.val.2 := by
  let E := actualCOSIndexedTensorBasisEquiv21 H g i j
  let z := E.symm w
  have h : (actualCOSPathOfIndexedTensor21 H g z).val = w.val := congrArg Subtype.val (E.apply_symm_apply w)
  exact ((congrArg (List.map (fun a : A => (H.target a,g a+1))) h).symm).trans
    (shapeMarks21 H g i z.1.val.1.1 z.1.val.1.2 z.1.val.2 z.2)

#print axioms actualCOSIndexedTensorBasisEquiv21
#print axioms actualCOSIndexedInverse_recoversEveryMark21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end