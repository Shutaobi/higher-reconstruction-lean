import HigherReconstruction.DiagonalKellerNativeHochBarSidePairUnderPrefixLookup21
import HigherReconstruction.DiagonalKellerNativeHochBarSideFirstTwoOverlap21

/-! The two selected successors at an arbitrary original prefix
are occurrence witnesses on the actual targets of the first faces.
The target equality below is structural, independent of an input
tuple or any choice of representative. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable (N : Table.{u,max u v,w} k S)

theorem nativeKellerSidePairUnderPrefix_target21 {x a y : S}
    (v : NativeHochShape31 S a y) {s : NativeHochShape31 S x a}
    (J : NativeKellerSidePairSite21 s) :
    ∀ d : ℤ,
    (nativeKellerSidePairFace21 N (nativeKellerSidePairUnderPrefix21 v J) d).target=
      nativeHochShapeAppend31 v (nativeKellerSidePairFace21 N J (d+nativeHochDeg31 v)).target := by
  induction v with
  | nil =>
    intro d
    change (nativeKellerSidePairFace21 N J d).target=(nativeKellerSidePairFace21 N J (d+0)).target
    exact congrArg (fun q : ℤ => (nativeKellerSidePairFace21 N J q).target) (add_zero d).symm
  | @cons y z p v ih =>
    intro d
    let make (q : ℤ) := NativeHochShape31.cons (z:=z) p
      (nativeHochShapeAppend31 v (nativeKellerSidePairFace21 N J q).target)
    change _=make (d+nativeHochDeg31 (.cons (z:=z) p v))
    have h : _=make ((d+(p-1))+nativeHochDeg31 v) :=
      congrArg (NativeHochShape31.cons (z:=z) p) (ih (d+(p-1)))
    have hd : (d+(p-1))+nativeHochDeg31 v=d+nativeHochDeg31 (.cons (z:=z) p v) := by
      change _=d+(p-1+nativeHochDeg31 v)
      exact add_assoc d (p-1) (nativeHochDeg31 v)
    exact h.trans (congrArg make hd)

private def prefixedTouch_castSite21 {x y : S} {s s' : NativeHochShape31 S x y}
    (e : s=s') (A : NativeKellerSidePairSite21 s) : NativeKellerSidePairSite21 s' := by
  cases e
  exact A

private theorem prefixedTouch_castGet21 {x y : S} {s s' : NativeHochShape31 S x y}
    (e : s=s') (j : ℕ) (A : NativeKellerSidePairSite21 s)
    (h : (nativeKellerSidePairSites21 s)[j]?=some A) :
    (nativeKellerSidePairSites21 s')[j]?=some (prefixedTouch_castSite21 e A) := by
  cases e
  exact h

theorem nativeKellerSidePairSites_prefixedTouching_successors21
    {x a₀ a₁ a₂ a₃ y : S} (v : NativeHochShape31 S a₃ y)
    (s : NativeHochShape31 S x a₀) (d p q r : ℤ) :
    let S₁ := NativeHochShape31.cons (z:=a₁) r s
    let S₂ := NativeHochShape31.cons (z:=a₂) q S₁
    let S₃ := NativeHochShape31.cons (z:=a₃) p S₂
    let W := nativeHochShapeAppend31 v S₃
    let kA := nativeHochLength31 v
    let H₀ : NativeKellerSidePairSite21 S₃ := .head S₁ p q
    let H₁ : NativeKellerSidePairSite21 S₃ := .tail p (.head s q r)
    let A₀ := nativeKellerSidePairUnderPrefix21 v H₀
    let A₁ := nativeKellerSidePairUnderPrefix21 v H₁
    let f₀ := nativeKellerSidePairFace21 N A₀ d
    let f₁ := nativeKellerSidePairFace21 N A₁ d
    ∃ (B₀ : NativeKellerSidePairSite21 f₀.target) (B₁ : NativeKellerSidePairSite21 f₁.target),
      (nativeKellerSidePairSites21 W)[kA]?=some A₀ ∧
      (nativeKellerSidePairSites21 W)[kA+1]?=some A₁ ∧
      (nativeKellerSidePairSites21 f₀.target)[kA]?=some B₀ ∧
      (nativeKellerSidePairSites21 f₁.target)[kA]?=some B₁ := by
  intro S₁ S₂ S₃ W kA H₀ H₁ A₀ A₁ f₀ f₁
  obtain ⟨ts,ht⟩ := nativeKellerSidePairSites_firstTwoOverlap21 (a₁:=a₁) (a₂:=a₂) (a₃:=a₃) s p q r
  have ho : nativeKellerSidePairSites21 S₃=H₀::H₁::ts := ht
  have l₀ : (nativeKellerSidePairSites21 S₃)[0]?=some H₀ := by rw [ho,List.getElem?_cons_zero]
  have l₁ : (nativeKellerSidePairSites21 S₃)[1]?=some H₁ := by
    rw [ho,List.getElem?_cons_succ,List.getElem?_cons_zero]
  have hPos : 0<nativeHochLength31 S₃ := Nat.succ_pos _
  have h₀ : (nativeKellerSidePairSites21 W)[kA]?=some A₀ :=
    (nativeKellerSidePairSites_underPrefix_get21 v S₃ hPos 0).trans
      (congrArg (Option.map (nativeKellerSidePairUnderPrefix21 v)) l₀)
  have h₁ : (nativeKellerSidePairSites21 W)[kA+1]?=some A₁ :=
    (nativeKellerSidePairSites_underPrefix_get21 v S₃ hPos 1).trans
      (congrArg (Option.map (nativeKellerSidePairUnderPrefix21 v)) l₁)
  let S₀' := NativeHochShape31.cons (z:=a₃) (p+q) S₁
  let S₁' := NativeHochShape31.cons (z:=a₃) p (.cons (z:=a₂) (q+r) s)
  let C₀ : NativeKellerSidePairSite21 S₀' := NativeKellerSidePairSite21.head (a₁:=a₁) (a₂:=a₃) s (p+q) r
  let C₁ : NativeKellerSidePairSite21 S₁' := NativeKellerSidePairSite21.head (a₁:=a₂) (a₂:=a₃) s p (q+r)
  have e₀ : f₀.target=nativeHochShapeAppend31 v S₀' := nativeKellerSidePairUnderPrefix_target21 N v H₀ d
  have e₁ : f₁.target=nativeHochShapeAppend31 v S₁' := nativeKellerSidePairUnderPrefix_target21 N v H₁ d
  have loc₀ : (nativeKellerSidePairSites21 S₀')[0]?=some C₀ := rfl
  have loc₁ : (nativeKellerSidePairSites21 S₁')[0]?=some C₁ := rfl
  have sh₀ : (nativeKellerSidePairSites21 (nativeHochShapeAppend31 v S₀'))[kA]?=
      some (nativeKellerSidePairUnderPrefix21 v C₀) :=
    (nativeKellerSidePairSites_underPrefix_get21 v S₀' (Nat.succ_pos _) 0).trans
      (congrArg (Option.map (nativeKellerSidePairUnderPrefix21 v)) loc₀)
  have sh₁ : (nativeKellerSidePairSites21 (nativeHochShapeAppend31 v S₁'))[kA]?=
      some (nativeKellerSidePairUnderPrefix21 v C₁) :=
    (nativeKellerSidePairSites_underPrefix_get21 v S₁' (Nat.succ_pos _) 0).trans
      (congrArg (Option.map (nativeKellerSidePairUnderPrefix21 v)) loc₁)
  let B₀ := prefixedTouch_castSite21 e₀.symm (nativeKellerSidePairUnderPrefix21 v C₀)
  let B₁ := prefixedTouch_castSite21 e₁.symm (nativeKellerSidePairUnderPrefix21 v C₁)
  exact ⟨B₀,B₁,h₀,h₁,prefixedTouch_castGet21 e₀.symm kA _ sh₀,prefixedTouch_castGet21 e₁.symm kA _ sh₁⟩

#print axioms nativeKellerSidePairUnderPrefix_target21
#print axioms nativeKellerSidePairSites_prefixedTouching_successors21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
