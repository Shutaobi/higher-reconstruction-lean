import HigherReconstruction.DiagonalBRTVNativeOutgoingPair31

/-! Exact lower-row correction when the outgoing pair's top
coordinate is an earlier genuine boundary; and the exact
obstruction to lifting an arbitrary top-row cohomology class. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalTower DiagonalWeights
open DiagonalClasses (H cycles cls exacts)
universe u v
variable {k : Type u} [Field k] {A B : Cochain.{u,v} k}

theorem actualNativeOutgoingProject_middleWitness31 (f : Chain A B) (p : ℤ)
    (x : cycles (actualNativeOutgoingPair31 f) (p+1))
    (h : x.val.1 ∈ DiagonalEnriched.boundaries A (p+1+1)) :
    ∃ b : cycles B (p+1),
      ((0,b.val) : (actualNativeOutgoingPair31 f).X (p+1))-x.val ∈
        DiagonalEnriched.boundaries (actualNativeOutgoingPair31 f) (p+1) := by
  obtain ⟨u,hu⟩ := (DiagonalEnriched.boundary_at (D:=A) (n:=p+1) x.val.1).mp h
  let v : (actualNativeOutgoingPair31 f).X p := (u,0)
  let z := x.val-(actualNativeOutgoingPair31 f).d p v
  have hz : (actualNativeOutgoingPair31 f).d (p+1) z=0 := by
    change (actualNativeOutgoingPair31 f).d (p+1) (x.val-(actualNativeOutgoingPair31 f).d p v)=0
    rw [map_sub,show (actualNativeOutgoingPair31 f).d (p+1) x.val=0 from x.property,
      (actualNativeOutgoingPair31 f).dd,sub_zero]
  have h₁ : z.1=0 := by
    change x.val.1-A.d (p+1) u=0
    rw [hu,sub_self]
  have h₂ : B.d (p+1) z.2 - twist (p+1+1) (f.app (p+1+1) z.1)=0 :=
    congrArg Prod.snd ((actualNativeOutgoingPair_d31 f (p+1) z).symm.trans hz)
  rw [h₁,map_zero] at h₂
  have hb : B.d (p+1) z.2=0 := by simpa [twist] using h₂
  let b : cycles B (p+1) := ⟨z.2,hb⟩
  refine ⟨b,(DiagonalEnriched.boundary_at (D:=actualNativeOutgoingPair31 f) (n:=p) _).mpr ⟨-v,?_⟩⟩
  have hpair : ((0,b.val) : (actualNativeOutgoingPair31 f).X (p+1))=z := Prod.ext h₁.symm rfl
  rw [hpair,map_neg]
  change -(actualNativeOutgoingPair31 f).d p v =
    (x.val-(actualNativeOutgoingPair31 f).d p v)-x.val
  abel

theorem actualNativeOutgoingProject_lift31 (f : Chain A B) (p : ℤ)
    (a : cycles A (p+1)) (h : f.app (p+1) a.val ∈ DiagonalEnriched.boundaries B (p+1)) :
    ∃ x : cycles (actualNativeOutgoingPair31 f) p, x.val.1=a.val := by
  obtain ⟨b,hb⟩ := (DiagonalEnriched.boundary_at (D:=B) (n:=p) _).mp h
  let x : (actualNativeOutgoingPair31 f).X p := (a.val,twist (p+1) b)
  refine ⟨⟨x,?_⟩,rfl⟩
  rw [actualNativeOutgoingPair_d31]
  apply Prod.ext
  · exact a.property
  · change B.d p (twist (p+1) b)-twist (p+1) (f.app (p+1) a.val)=0
    by_cases ha : (p+1)%2=0 <;> simp [twist,ha,hb]

theorem actualNativeOutgoingProject_detect31 (f : Chain A B) (p : ℤ)
    (x : cycles (actualNativeOutgoingPair31 f) p) :
    f.app (p+1) x.val.1 ∈ DiagonalEnriched.boundaries B (p+1) := by
  have hx : B.d p x.val.2-twist (p+1) (f.app (p+1) x.val.1)=0 :=
    congrArg Prod.snd ((actualNativeOutgoingPair_d31 f p x.val).symm.trans x.property)
  have h := sub_eq_zero.mp hx
  refine (DiagonalEnriched.boundary_at (D:=B) (n:=p) _).mpr ⟨twist (p+1) x.val.2,?_⟩
  by_cases ha : (p+1)%2=0
  · simpa [twist,ha] using h
  · simp [twist,ha,h]

#print axioms actualNativeOutgoingProject_middleWitness31
#print axioms actualNativeOutgoingProject_lift31
#print axioms actualNativeOutgoingProject_detect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
