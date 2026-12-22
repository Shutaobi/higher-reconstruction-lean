import HigherReconstruction.DiagonalKellerNativeHochBarSideNestedLastPair21

/-! Ordered decomposition of the original adjacent-pair site list under
right exterior insertion. The inherited sites are the old list with the
same append at each site. The only extra occurrence is the final pair
when the old side is nonempty. Both lists concern the literal shapes. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe w
variable {S : Type w}

def nativeKellerSidePairSiteAppendLast21 {b y : S} {s : NativeHochShape31 S b y}
    (J : NativeKellerSidePairSite21 s) (x : S) (r : ℤ) :
    NativeKellerSidePairSite21 (nativeHochShapeAppend31 s (.cons (z:=b) r (.nil x))) :=
  match J with
  | .head t p q =>
    .head (nativeHochShapeAppend31 t (.cons (z:=b) r (.nil x))) p q
  | .tail p H => .tail p (nativeKellerSidePairSiteAppendLast21 H x r)

private def nativeKellerSidePairAppendNewHead21 {b y z : S} (s : NativeHochShape31 S b y)
    (x : S) (p r : ℤ) :
    List (NativeKellerSidePairSite21
      (.cons (z:=z) p (nativeHochShapeAppend31 s (.cons (z:=b) r (.nil x))))) :=
  NativeHochShape31.rec (motive:=fun _ t =>
    List (NativeKellerSidePairSite21
      (.cons (z:=z) p (nativeHochShapeAppend31 t (.cons (z:=b) r (.nil x))))))
    [NativeKellerSidePairSite21.head (a₁:=b) (a₂:=z) (.nil x) p r]
    (fun {_ _} _ _ _ => []) s

def nativeKellerSidePairAppendNew21 {b y : S} (s : NativeHochShape31 S b y) (x : S) (r : ℤ) :
    List (NativeKellerSidePairSite21 (nativeHochShapeAppend31 s (.cons (z:=b) r (.nil x)))) :=
  NativeHochShape31.rec (motive:=fun _ t =>
    List (NativeKellerSidePairSite21 (nativeHochShapeAppend31 t (.cons (z:=b) r (.nil x)))))
    []
    (fun {_ z} p t ih =>
      nativeKellerSidePairAppendNewHead21 (z:=z) t x p r ++
        ih.map (NativeKellerSidePairSite21.tail (z:=z) p)) s

theorem nativeKellerSidePairSites_appendLast21 {b y : S} (s : NativeHochShape31 S b y)
    (x : S) (r : ℤ) :
    nativeKellerSidePairSites21 (nativeHochShapeAppend31 s (.cons (z:=b) r (.nil x))) =
      (nativeKellerSidePairSites21 s).map (fun J => nativeKellerSidePairSiteAppendLast21 J x r) ++
        nativeKellerSidePairAppendNew21 s x r := by
  induction s with
  | nil => rfl
  | @cons y z p s ih =>
    cases s with
    | nil => rfl
    | @cons c y q t =>
      let v : NativeHochShape31 S b y := .cons (z:=y) q t
      let U := nativeHochShapeAppend31 v (.cons (z:=b) r (.nil x))
      let h₀ : NativeKellerSidePairSite21 (.cons (z:=z) p v) :=
        NativeKellerSidePairSite21.head (a₁:=y) (a₂:=z) t p q
      let h₁ : NativeKellerSidePairSite21 (.cons (z:=z) p U) :=
        NativeKellerSidePairSite21.head (a₁:=y) (a₂:=z)
          (nativeHochShapeAppend31 t (.cons (z:=b) r (.nil x))) p q
      let T₀ : NativeKellerSidePairSite21 v → NativeKellerSidePairSite21 (.cons (z:=z) p v) :=
        NativeKellerSidePairSite21.tail (z:=z) p
      let T₁ : NativeKellerSidePairSite21 U → NativeKellerSidePairSite21 (.cons (z:=z) p U) :=
        NativeKellerSidePairSite21.tail (z:=z) p
      let A : NativeKellerSidePairSite21 (.cons (z:=z) p v) → NativeKellerSidePairSite21 (.cons (z:=z) p U) :=
        fun J => nativeKellerSidePairSiteAppendLast21 J x r
      have hh : nativeKellerSidePairSites21 U =
          (nativeKellerSidePairSites21 v).map (fun J => nativeKellerSidePairSiteAppendLast21 J x r) ++
            nativeKellerSidePairAppendNew21 v x r := ih
      change h₁ :: (nativeKellerSidePairSites21 U).map T₁ =
        ((h₀ :: (nativeKellerSidePairSites21 v).map T₀).map A) ++
          (nativeKellerSidePairAppendNew21 v x r).map T₁
      have hhead : h₁ = A h₀ := by
        first
        | rfl
        | simp only [h₁,A,h₀,nativeKellerSidePairSiteAppendLast21]
      have hmap : (T₁ ∘ (fun J : NativeKellerSidePairSite21 v =>
          nativeKellerSidePairSiteAppendLast21 J x r)) = A ∘ T₀ := by
        funext J
        change NativeKellerSidePairSite21.tail (z:=z) p (nativeKellerSidePairSiteAppendLast21 J x r) =
          nativeKellerSidePairSiteAppendLast21 (NativeKellerSidePairSite21.tail (z:=z) p J) x r
        first
        | rfl
        | rw [nativeKellerSidePairSiteAppendLast21]
      rw [hh]
      simp only [List.map_append,List.map_cons,List.cons_append,List.map_map,hhead,hmap]

theorem nativeKellerSidePairAppendNew_nil21 (b x : S) (r : ℤ) :
    nativeKellerSidePairAppendNew21 (.nil b) x r = [] :=
  rfl

theorem nativeKellerSidePairAppendNew_nested21 {b₀ b₁ y : S}
    (s : NativeHochShape31 S b₁ y) (x : S) (p r : ℤ) :
    nativeKellerSidePairAppendNew21 (nativeHochShapeAppend31 s (.cons (z:=b₁) p (.nil b₀))) x r =
      [nativeKellerSideNestedLastPairSite21 (x:=x) (b₀:=b₀) s p r] := by
  induction s with
  | nil => rfl
  | @cons y z q s ih =>
    let v := nativeHochShapeAppend31 s (.cons (z:=b₁) p (.nil b₀))
    let U : NativeHochShape31 S x y :=
      nativeHochShapeAppend31 v (.cons (z:=b₀) r (.nil x))
    let Q := NativeKellerSidePairSite21 (.cons (z:=z) q U)
    let T : NativeKellerSidePairSite21 U → Q := NativeKellerSidePairSite21.tail (z:=z) q
    have h₀ : (show List Q from nativeKellerSidePairAppendNewHead21 (z:=z) v x q r) = [] := by
      cases s <;> rfl
    have h₁ : nativeKellerSidePairAppendNew21 v x r =
        ([nativeKellerSideNestedLastPairSite21 (x:=x) (b₀:=b₀) s p r] :
          List (NativeKellerSidePairSite21 U)) := ih
    change (show List Q from nativeKellerSidePairAppendNewHead21 (z:=z) v x q r) ++
        (nativeKellerSidePairAppendNew21 v x r).map T =
      ([T (nativeKellerSideNestedLastPairSite21 (x:=x) (b₀:=b₀) s p r)] : List Q)
    rw [h₀,h₁]

#print axioms nativeKellerSidePairSiteAppendLast21
#print axioms nativeKellerSidePairSites_appendLast21
#print axioms nativeKellerSidePairAppendNew_nil21
#print axioms nativeKellerSidePairAppendNew_nested21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
