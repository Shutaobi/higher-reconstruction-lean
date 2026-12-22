import HigherReconstruction.DiagonalKellerNativeHochBarSidePairSites21

/-! Two disjoint native merge paths, before any exterior Total read.
The later pair is an occurrence in the original suffix beyond the
first two letters. No removal or test of equal-valued face maps. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe u v w
variable {k : Type u} [Field k] {S : Type w}

theorem nativeKellerSidePairSites_tail_get21 {x y z : S}
    (s : NativeHochShape31 S x y) (p : ℤ) (j : ℕ) :
    (nativeKellerSidePairSites21 (.cons (z:=z) p s))[j+1]? =
      ((nativeKellerSidePairSites21 s)[j]?).map (NativeKellerSidePairSite21.tail (z:=z) p) := by
  cases s with
  | nil => rfl
  | @cons a y q s =>
    let W : NativeHochShape31 S x y := .cons (z:=y) q s
    let push : NativeKellerSidePairSite21 W → NativeKellerSidePairSite21 (.cons (z:=z) p W) :=
      NativeKellerSidePairSite21.tail (z:=z) p
    change (NativeKellerSidePairSite21.head (a₁:=y) (a₂:=z) s p q ::
      (nativeKellerSidePairSites21 W).map push)[j+1]? = ((nativeKellerSidePairSites21 W)[j]?).map push
    rw [List.getElem?_cons_succ,List.getElem?_map]

theorem nativeKellerSidePairSites_disjointHeadTailRanks21
    (N : Table.{u,max u v,w} k S) {x a₀ a₁ a₂ : S}
    {s : NativeHochShape31 S x a₀} (J : NativeKellerSidePairSite21 s) (d p q : ℤ)
    (j : ℕ) (h : (nativeKellerSidePairSites21 s)[j]?=some J) :
    let S₁ := NativeHochShape31.cons (z:=a₁) q s
    let S₂ := NativeHochShape31.cons (z:=a₂) p S₁
    let H₀ : NativeKellerSidePairSite21 S₂ :=
      NativeKellerSidePairSite21.head (a₁:=a₁) (a₂:=a₂) s p q
    let H₁ : NativeKellerSidePairSite21 S₂ := .tail p (.tail q J)
    let T₀ := (nativeKellerSidePairFace21 N H₀ d).target
    let T₁ := (nativeKellerSidePairFace21 N H₁ d).target
    let K₀ : NativeKellerSidePairSite21 T₀ := .tail (p+q) J
    let K₁ : NativeKellerSidePairSite21 T₁ :=
      .head (nativeKellerSidePairFace21 N J (d+(p-1)+(q-1))).target p q
    (nativeKellerSidePairSites21 S₂)[0]?=some H₀ ∧
      (nativeKellerSidePairSites21 S₂)[j+2]?=some H₁ ∧
      (nativeKellerSidePairSites21 T₀)[j+1]?=some K₀ ∧
      (nativeKellerSidePairSites21 T₁)[0]?=some K₁ := by
  intro S₁ S₂ H₀ H₁ T₀ T₁ K₀ K₁
  have h₁ : (nativeKellerSidePairSites21 S₁)[j+1]?=some (.tail q J) := by
    rw [show (nativeKellerSidePairSites21 S₁)[j+1]? =
      ((nativeKellerSidePairSites21 s)[j]?).map (NativeKellerSidePairSite21.tail (z:=a₁) q) from
      nativeKellerSidePairSites_tail_get21 (z:=a₁) s q j,h,Option.map_some]
  refine ⟨rfl,?_,?_,rfl⟩
  · change (nativeKellerSidePairSites21 S₂)[(j+1)+1]?=some H₁
    rw [show (nativeKellerSidePairSites21 S₂)[(j+1)+1]? =
      ((nativeKellerSidePairSites21 S₁)[j+1]?).map (NativeKellerSidePairSite21.tail (z:=a₂) p) from
      nativeKellerSidePairSites_tail_get21 (z:=a₂) S₁ p (j+1),h₁,Option.map_some]
  · rw [show (nativeKellerSidePairSites21 T₀)[j+1]? =
      ((nativeKellerSidePairSites21 s)[j]?).map (NativeKellerSidePairSite21.tail (z:=a₂) (p+q)) from
      nativeKellerSidePairSites_tail_get21 (z:=a₂) s (p+q) j,h,Option.map_some]

#print axioms nativeKellerSidePairSites_tail_get21
#print axioms nativeKellerSidePairSites_disjointHeadTailRanks21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
