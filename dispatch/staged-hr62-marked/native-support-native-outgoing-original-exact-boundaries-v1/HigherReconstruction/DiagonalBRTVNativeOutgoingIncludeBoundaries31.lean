import HigherReconstruction.DiagonalBRTVNativeOutgoingPair31

/-! Exact boundary witness at the included lower row; using the
actual negative and parity of the degree in the original pair. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalTower DiagonalWeights
open DiagonalClasses (H cycles cls exacts)
universe u v
variable {k : Type u} [Field k] {A B : Cochain.{u,v} k}

theorem actualNativeOutgoingInclude_detect31 (f : Chain A B) (p : ℤ) (b : cycles B (p+1))
    (h : ((0,b.val) : (actualNativeOutgoingPair31 f).X (p+1)) ∈
       DiagonalEnriched.boundaries (actualNativeOutgoingPair31 f) (p+1)) :
    ∃ a : cycles A (p+1), f.app (p+1) a.val-b.val ∈ DiagonalEnriched.boundaries B (p+1) := by
  obtain ⟨v,hv⟩ := (DiagonalEnriched.boundary_at (D:=actualNativeOutgoingPair31 f) (n:=p) _).mp h
  rw [actualNativeOutgoingPair_d31] at hv
  have h₁ : A.d (p+1) v.1=0 := congrArg Prod.fst hv
  have h₂ : B.d p v.2-twist (p+1) (f.app (p+1) v.1)=b.val := congrArg Prod.snd hv
  let a : cycles A (p+1) := ⟨-twist (p+1) v.1,by
    change A.d (p+1) (-twist (p+1) v.1)=0
    by_cases hs : (p+1)%2=0 <;> simp [twist,hs,h₁]⟩
  refine ⟨a,(DiagonalEnriched.boundary_at (D:=B) (n:=p) _).mpr ⟨-v.2,?_⟩⟩
  have ha : f.app (p+1) a.val = -twist (p+1) (f.app (p+1) v.1) := by
    change f.app (p+1) (-twist (p+1) v.1) = _
    by_cases hs : (p+1)%2=0 <;> simp [twist,hs]
  rw [map_neg,ha,← h₂]
  abel

theorem actualNativeOutgoingInclude_lift31 (f : Chain A B) (p : ℤ)
    (a : cycles A (p+1)) (b : cycles B (p+1))
    (h : f.app (p+1) a.val-b.val ∈ DiagonalEnriched.boundaries B (p+1)) :
    ((0,b.val) : (actualNativeOutgoingPair31 f).X (p+1)) ∈
      DiagonalEnriched.boundaries (actualNativeOutgoingPair31 f) (p+1) := by
  obtain ⟨v,hv⟩ := (DiagonalEnriched.boundary_at (D:=B) (n:=p) _).mp h
  let y : (actualNativeOutgoingPair31 f).X p := (-twist (p+1) a.val,-v)
  refine (DiagonalEnriched.boundary_at (D:=actualNativeOutgoingPair31 f) (n:=p) _).mpr ⟨y,?_⟩
  rw [actualNativeOutgoingPair_d31]
  have ha : A.d (p+1) a.val=0 := a.property
  apply Prod.ext
  · change A.d (p+1) (-twist (p+1) a.val)=0
    by_cases hs : (p+1)%2=0 <;> simp [twist,hs,ha]
  · have hs : twist (p+1) (f.app (p+1) (-twist (p+1) a.val))=-f.app (p+1) a.val := by
      by_cases hp : (p+1)%2=0 <;> simp [twist,hp]
    change B.d p (-v)-twist (p+1) (f.app (p+1) (-twist (p+1) a.val))=b.val
    rw [map_neg,hv,hs]
    abel

#print axioms actualNativeOutgoingInclude_detect31
#print axioms actualNativeOutgoingInclude_lift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
