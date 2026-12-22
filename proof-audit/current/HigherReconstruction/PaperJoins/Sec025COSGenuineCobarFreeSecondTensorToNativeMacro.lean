import HigherReconstruction.PaperJoins.Sec025COSAllShapesTrueTensorDirectSumBoundary
import HigherReconstruction.PaperJoins.Sec025COSGenuineColoredUnitQuotient

/-! The *second* tensor layer of ΩB, prior to the two unit relations.
Its arrows are whole, genuine, positive original paths, not formal
labels or indecomposables chosen in a different category. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open BarTriangular
open scoped Classical DirectSum
variable {A O : Type}

abbrev ActualCobarGenerator21 (H : Incidence A O) :=
  Σ q : O × O, OriginalPositivePath21 H q.1 q.2

def actualCobarGenInc21 (H : Incidence A O) : Incidence (ActualCobarGenerator21 H) O :=
  ⟨fun a => a.1.1,fun a => a.1.2⟩

abbrev actualCobarGenWord21 (H : Incidence A O) (a : ActualCobarGenerator21 H) : List A := a.2.val

private theorem genWordInj21 (H : Incidence A O) : Function.Injective (actualCobarGenWord21 H) := by
  rintro ⟨⟨i,j⟩,⟨v,p,hn⟩⟩ ⟨⟨t,r⟩,⟨w,q,_⟩⟩ e
  change v=w at e
  subst w
  obtain ⟨hi,hj⟩ := ends p q hn
  change i = t at hi
  change j = r at hj
  cases hi
  cases hj
  rfl

/-- Includes the empty free-category identity in Hom(i,i), not between
different vertices. Outer generators already carry their inner endpoints. -/
abbrev ActualCobarFreePath21 (H : Incidence A O) (i j : O) :=
  {w : List (ActualCobarGenerator21 H) // (actualCobarGenInc21 H).Path i j w}

private theorem appendLicensed21 {B : Type} {K : Incidence B O} {i j t : O}
    {l r : List B} (p : K.Path i j l) : K.Path j t r → K.Path i t (l++r) := by
  induction p with
  | nil => exact fun q => q
  | cons a b _ ih => exact fun q => .cons a b (ih q)

private theorem eraseLicensed21 (H : Incidence A O) {i j : O} {w : List (ActualCobarGenerator21 H)}
    (p : (actualCobarGenInc21 H).Path i j w) :
    H.Path i j (w.map (actualCobarGenWord21 H)).flatten := by
  induction p with
  | nil => exact .nil _
  | @cons i t j a v hs ht _ ih =>
    change a.1.1 = i at hs
    change a.1.2 = t at ht
    have h : H.Path a.1.1 a.1.2 (actualCobarGenWord21 H a) := a.2.property.1
    rw [hs,ht] at h
    exact appendLicensed21 h ih

def actualCobarFreeToMacro21 (H : Incidence A O) {i j : O} (x : ActualCobarFreePath21 H i j) :
    Macro H i j := by
  refine ⟨x.val.map (actualCobarGenWord21 H),?_,eraseLicensed21 H x.property⟩
  intro b hb
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
  exact a.2.property.2

private theorem recoverBlocks21 (H : Incidence A O) :
    ∀ (bs : List (List A)) (i j : O), (∀ b ∈ bs, b ≠ []) → H.Path i j bs.flatten →
    ∃ x : ActualCobarFreePath21 H i j, x.val.map (actualCobarGenWord21 H)=bs
  | [],i,j,_,p => by
    change H.Path i j [] at p
    cases p
    exact ⟨⟨[],.nil _⟩,rfl⟩
  | v::bs,i,j,hm,hp => by
    obtain ⟨t,hv,ht⟩ := cut (show H.Path i j (v++bs.flatten) from hp)
    obtain ⟨⟨ws,hw⟩,he⟩ := recoverBlocks21 H bs t j (fun b hb => hm b (List.mem_cons_of_mem v hb)) ht
    let a : ActualCobarGenerator21 H := ⟨(i,t),⟨v,hv,hm v List.mem_cons_self⟩⟩
    exact ⟨⟨a::ws,.cons rfl rfl hw⟩,congrArg (List.cons v) he⟩

def actualCobarFreeMacroEquiv21 (H : Incidence A O) (i j : O) :
    ActualCobarFreePath21 H i j ≃ Macro H i j := by
  apply Equiv.ofBijective (actualCobarFreeToMacro21 H)
  constructor
  · intro x y e
    exact Subtype.ext ((genWordInj21 H).list_map (congrArg Subtype.val e))
  · intro P
    obtain ⟨x,e⟩ := recoverBlocks21 H P.val i j P.property.1 P.property.2
    exact ⟨x,Subtype.ext e⟩

def actualCobarFreeHomLinear21 (k : Type) [Field k] (H : Incidence A O) (i j : O) :
    (ActualCobarFreePath21 H i j →₀ k) ≃ₗ[k] (Macro H i j →₀ k) :=
  Finsupp.mapDomain.linearEquiv k k (actualCobarFreeMacroEquiv21 H i j)

theorem actualCobarFreeMacro_generator21 (H : Incidence A O) {i j : O}
    (v : OriginalPositivePath21 H i j) :
    let a : ActualCobarGenerator21 H := ⟨(i,j),v⟩
    actualCobarFreeMacroEquiv21 H i j ⟨[a],.cons rfl rfl (.nil j)⟩ =
      block v.val v.property.1 v.property.2 := rfl

theorem actualCobarFreeMacro_empty21 (H : Incidence A O) (i : O) :
    actualCobarFreeMacroEquiv21 H i i ⟨[],.nil i⟩ = empty H i := rfl

theorem actualCobarFreeMacro_paste21 (H : Incidence A O) {i j t : O}
    (x : ActualCobarFreePath21 H i j) (y : ActualCobarFreePath21 H j t) :
    actualCobarFreeMacroEquiv21 H i t ⟨x.val++y.val,appendLicensed21 x.property y.property⟩ =
      paste (actualCobarFreeMacroEquiv21 H i j x) (actualCobarFreeMacroEquiv21 H j t y) :=
  Subtype.ext (List.map_append)

theorem actualCobarFreeMacro_degree21 (H : Incidence A O) (g : A → ℤ) {i j : O}
    (x : ActualCobarFreePath21 H i j) :
    degree (fun p : List A => degree g p+1) (actualCobarFreeMacroEquiv21 H i j x).val =
      degree (fun a => degree g (actualCobarGenWord21 H a)+1) x.val := by
  change ((x.val.map (actualCobarGenWord21 H)).map (fun p => degree g p+1)).sum = _
  simp only [degree,List.map_map,Function.comp_def]

/-- The positive part is the actual free tensor category without the newly
adjoined local degree-zero identity. The inverse recovers each actual
intermediate vertex, also when basis arrows are repeated. -/
def actualCobarPositiveMacroEquiv21 (H : Incidence A O) (i j : O) :
    OriginalPositivePath21 (actualCobarGenInc21 H) i j ≃ {P : Macro H i j // P.val ≠ []} := by
  let f := fun x : OriginalPositivePath21 (actualCobarGenInc21 H) i j =>
    (⟨actualCobarFreeToMacro21 H ⟨x.val,x.property.1⟩,
      fun e => x.property.2 (List.map_eq_nil_iff.mp e)⟩ : {P : Macro H i j // P.val ≠ []})
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    have hv := congrArg (fun z : {P : Macro H i j // P.val ≠ []} => z.val.val) h
    exact Subtype.ext ((genWordInj21 H).list_map hv)
  · rintro ⟨P,hP⟩
    obtain ⟨⟨x,p⟩,e⟩ := recoverBlocks21 H P.val i j P.property.1 P.property.2
    have hx : x ≠ [] := by
      intro h
      exact hP (e.symm.trans (congrArg (List.map (actualCobarGenWord21 H)) h))
    exact ⟨⟨x,p,hx⟩,Subtype.ext (Subtype.ext e)⟩

/-- Apply the original true-tensor basis theorem to the generating
quiver B∞A[-1]. Use its underlying linear map, NOT an extra exterior
bar suspension: each generator still contributes deg_g(w)+1 to Ω. -/
def actualCobarTrueSecondTensorLinear21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ) (i j : O) :
    (⨁ d : ActualCOSPositiveShape21 j, ActualCOSLayoutTensor21 k (actualCobarGenInc21 H)
      (fun a => degree g (actualCobarGenWord21 H a)) i d) ≃ₗ[k]
      ({P : Macro H i j // P.val ≠ []} →₀ k) :=
  (actualCOSAllShapeTensorPositive21 k (actualCobarGenInc21 H)
    (fun a => degree g (actualCobarGenWord21 H a)) i j).trans
    (Finsupp.mapDomain.linearEquiv k k (actualCobarPositiveMacroEquiv21 H i j))

#print axioms actualCobarFreeMacroEquiv21
#print axioms actualCobarFreeHomLinear21
#print axioms actualCobarFreeMacro_generator21
#print axioms actualCobarFreeMacro_paste21
#print axioms actualCobarFreeMacro_degree21
#print axioms actualCobarTrueSecondTensorLinear21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end