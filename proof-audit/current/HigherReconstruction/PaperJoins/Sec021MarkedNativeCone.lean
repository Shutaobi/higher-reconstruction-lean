import HigherReconstruction.DiagonalBRTVNativeTestConeIncludeNaturality31
import HigherReconstruction.DiagonalBRTVNativeTestPrecomposeLift31
import HigherReconstruction.DiagonalBRTVNativeTestProjectionNormalized31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower
open DiagonalClasses (cycles cls onH)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {X Y Z C : S}

/-- Display the receiving test with the first test's literal first arrow.
Its object, second arrow and nullhomotopy are unchanged. -/
def nativeMarkedAlignedTest21 (t : L.Test X Y Z) (s : L.Test X Y C)
    (same : s.f = t.f) : L.Test X Y C where
  f := t.f
  i := s.i
  h := s.h
  dh := s.dh.trans (congrArg (fun f : L.ZMap X Y 0 =>
    L.m (zero_add 0) s.i.val f.val) same)

theorem nativeMarkedAlignedTest_eq21 (t : L.Test X Y Z) (s : L.Test X Y C)
    (same : s.f = t.f) : nativeMarkedAlignedTest21 t s same = s := by
  cases s with
  | mk f' i h dh =>
    change f' = t.f at same
    subst f'
    rfl

/-- Read the original first identity lift through exactly the second test.
The previous lemma identifies the aligned presentation with that very s. -/
def nativeMarkedComparisonFromLift21 (t : L.Test X Y Z) (s : L.Test X Y C)
    (same : s.f = t.f) (p : NativeTestIdConeLift31 t) : L.Hom Z C 0 :=
  onH ((nativeMarkedAlignedTest21 t s same).check Z) 0
    (cls (mappingCone (Table.post Z t.f)) 0 p.x)

/-- This particular comparison, not an unspecified third-object arrow,
carries the original positively graded connecting class to the first one. -/
theorem nativeMarkedComparison_connecting21 (t : L.Test X Y Z) (s : L.Test X Y C)
    (same : s.f = t.f) (ht : t.represents) (hs : s.represents)
    (p : NativeTestIdConeLift31 t) :
    L.comp (show (0+1)+(0:ℤ)=0+1 by decide) (actualNativeTestConnectingClass31 s hs)
      (nativeMarkedComparisonFromLift21 t s same p) = actualNativeTestConnectingClass31 t ht := by
  cases s with
  | mk f' i h dh =>
    change f' = t.f at same
    subst f'
    let s₀ : L.Test X Y C := ⟨t.f,i,h,dh⟩
    let a := cls (mappingCone (Table.post Z t.f)) 0 p.x
    have eid : onH (t.check Z) 0 a = L.ident Z :=
      actualNativeQuasiLift_classReadAt31 (t.check Z) (show (-1:ℤ)+1=0 by decide)
        p.x (⟨L.id Z,L.closed Z⟩ : cycles (L.hom Z Z) 0) p.b p.eq
    change L.comp (show (0+1)+(0:ℤ)=0+1 by decide) (actualNativeTestConnectingClass31 s₀ hs)
      (onH (s₀.check Z) 0 a) = actualNativeTestConnectingClass31 t ht
    calc
      _ = actualNativeConeProjectionH31 (Table.post Z t.f) 0 a :=
        (actualNativeTestProjection_matchesCompNormalized31 s₀ hs 0 a).symm
      _ = L.comp (show (0+1)+(0:ℤ)=0+1 by decide) (actualNativeTestConnectingClass31 t ht)
            (onH (t.check Z) 0 a) :=
        actualNativeTestProjection_matchesCompNormalized31 t ht 0 a
      _ = _ := by
        rw [eid]
        exact (L.unitH (actualNativeTestConnectingClass31 t ht)).2

/-- In particular, for independently chosen actual identity lifts of the two
tests the second components satisfy the same marked equation, with no minus. -/
theorem nativeMarkedComparison_twoIdLifts21 (t : L.Test X Y Z) (s : L.Test X Y C)
    (same : s.f = t.f) (ht : t.represents) (hs : s.represents)
    (p : NativeTestIdConeLift31 t) (q : NativeTestIdConeLift31 s) :
    L.comp (show (0+1)+(0:ℤ)=0+1 by decide)
      (cls (L.hom C X) (0+1) (actualNativeConeSecondCycle31 (Table.post C s.f) q.x))
      (nativeMarkedComparisonFromLift21 t s same p) =
      cls (L.hom Z X) (0+1) (actualNativeConeSecondCycle31 (Table.post Z t.f) p.x) := by
  rw [← actualNativeTestConnectingClass_anyLift31 s hs q,
    ← actualNativeTestConnectingClass_anyLift31 t ht p]
  exact nativeMarkedComparison_connecting21 t s same ht hs p

#print axioms nativeMarkedComparison_connecting21
#print axioms nativeMarkedComparison_twoIdLifts21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower
open DiagonalClasses (H cycles cls exacts onH onH_cls onH_bij)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {X Y Z C V W : S}

private theorem nativeMarkedPrecomposeRead21 (s : L.Test X Y C)
    (x : cycles (mappingCone (Table.post W s.f)) 0) (z : L.ZMap V W 0) :
    onH (s.check V) 0 (cls (mappingCone (Table.post V s.f)) 0
      (actualNativeTestConePrecomposeCycle31 s x z)) =
      L.comp (zero_add 0) (onH (s.check W) 0 (cls (mappingCone (Table.post W s.f)) 0 x)) (cls (L.hom V W) 0 z) := by
  rw [onH_cls,onH_cls,L.comp_cls]
  exact congrArg (cls (L.hom V C) 0) (Subtype.ext (actualNativeTestConePrecompose_ev31 s x z))

private theorem nativeMarkedIdCheck21 (t : L.Test X Y Z) (p : NativeTestIdConeLift31 t) :
    onH (t.check Z) 0 (cls (mappingCone (Table.post Z t.f)) 0 p.x) = L.ident Z :=
  actualNativeQuasiLift_classReadAt31 (t.check Z) (show (-1:ℤ)+1=0 by decide)
    p.x (⟨L.id Z,L.closed Z⟩ : cycles (L.hom Z Z) 0) p.b p.eq

/-- Right precomposition of the original identity lift computes the same
comparison on every degree-zero cone class. The receiving test need not
be quasi-isomorphic for this identity. -/
theorem nativeMarkedComparison_read21 (t : L.Test X Y Z) (s : L.Test X Y C)
    (same : s.f = t.f) (ht : t.represents) (p : NativeTestIdConeLift31 t)
    (a : H (mappingCone (Table.post W t.f)) 0) :
    L.comp (zero_add 0) (nativeMarkedComparisonFromLift21 t s same p) (onH (t.check W) 0 a) =
      onH ((nativeMarkedAlignedTest21 t s same).check W) 0 a := by
  cases s with
  | mk f' i h dh =>
    change f' = t.f at same
    subst f'
    let s₀ : L.Test X Y C := ⟨t.f,i,h,dh⟩
    let u := onH (s₀.check Z) 0 (cls (mappingCone (Table.post Z t.f)) 0 p.x)
    change L.comp (zero_add 0) u (onH (t.check W) 0 a) = onH (s₀.check W) 0 a
    obtain ⟨z,hz⟩ := (exacts (L.hom W Z) 0).mkQ_surjective (onH (t.check W) 0 a)
    let y := actualNativeTestConePrecomposeCycle31 t p.x z
    have hy : onH (t.check W) 0 (cls (mappingCone (Table.post W t.f)) 0 y) = cls (L.hom W Z) 0 z :=
      (actualNativeTestPrecomposeLift_read31 t p z).trans (actualNativeTestLeftIdCycle_castClass31 z)
    have hya : cls (mappingCone (Table.post W t.f)) 0 y = a :=
      (onH_bij (t.check W) (ht W) 0).1 (hy.trans hz)
    have ys : actualNativeTestConePrecomposeCycle31 s₀ p.x z = y := Subtype.ext rfl
    calc
      _ = L.comp (zero_add 0) u (cls (L.hom W Z) 0 z) :=
        congrArg (L.comp (zero_add 0) u) hz.symm
      _ = onH (s₀.check W) 0 (cls (mappingCone (Table.post W t.f)) 0
              (actualNativeTestConePrecomposeCycle31 s₀ p.x z)) :=
        (nativeMarkedPrecomposeRead21 s₀ p.x z).symm
      _ = onH (s₀.check W) 0 a := congrArg (onH (s₀.check W) 0)
        ((congrArg (cls (mappingCone (Table.post W t.f)) 0) ys).trans hya)

private theorem nativeMarkedPostIdent21 (i : L.ZMap Y Z 0) :
    onH (Table.post Y i) 0 (L.ident Y) = Table.degreeZero i :=
  ((L.comp_cls (zero_add 0) i (⟨L.id Y,L.closed Y⟩ : L.ZMap Y Y 0)).symm).trans
    (L.unitH (Table.degreeZero i)).2

/-- The second marked arrow is preserved by the comparison already used
for the positive connecting class. -/
theorem nativeMarkedComparison_middle21 (t : L.Test X Y Z) (s : L.Test X Y C)
    (same : s.f = t.f) (ht : t.represents) (p : NativeTestIdConeLift31 t) :
    L.comp (zero_add 0) (nativeMarkedComparisonFromLift21 t s same p) (Table.degreeZero t.i) =
      Table.degreeZero s.i := by
  cases s with
  | mk f' i h dh =>
    change f' = t.f at same
    subst f'
    let s₀ : L.Test X Y C := ⟨t.f,i,h,dh⟩
    let a := onH (actualNativeConeInclude31 (Table.post Y t.f)) 0 (L.ident Y)
    have bt : onH (t.check Y) 0 a = Table.degreeZero t.i :=
      (actualNativeTestConeInclude_checkH31 t Y 0 (L.ident Y)).trans (nativeMarkedPostIdent21 t.i)
    have bs : onH (s₀.check Y) 0 a = Table.degreeZero s₀.i :=
      (actualNativeTestConeInclude_checkH31 s₀ Y 0 (L.ident Y)).trans (nativeMarkedPostIdent21 s₀.i)
    change L.comp (zero_add 0) (nativeMarkedComparisonFromLift21 t s₀ rfl p) (Table.degreeZero t.i) =
      Table.degreeZero s₀.i
    exact ((congrArg (L.comp (zero_add 0) (nativeMarkedComparisonFromLift21 t s₀ rfl p)) bt.symm).trans
      (nativeMarkedComparison_read21 t s₀ rfl ht p a)).trans bs

/-- Swapping the same two tests and taking the other actual identity lift
gives the inverse of this very comparison; both compositions are marked. -/
theorem nativeMarkedComparison_inverses21 (t : L.Test X Y Z) (s : L.Test X Y C)
    (same : s.f = t.f) (ht : t.represents) (hs : s.represents)
    (p : NativeTestIdConeLift31 t) (q : NativeTestIdConeLift31 s) :
    L.comp (zero_add 0) (nativeMarkedComparisonFromLift21 s t same.symm q)
        (nativeMarkedComparisonFromLift21 t s same p) = L.ident Z ∧
      L.comp (zero_add 0) (nativeMarkedComparisonFromLift21 t s same p)
        (nativeMarkedComparisonFromLift21 s t same.symm q) = L.ident C := by
  cases s with
  | mk f' i h dh =>
    change f' = t.f at same
    subst f'
    let s₀ : L.Test X Y C := ⟨t.f,i,h,dh⟩
    exact ⟨(nativeMarkedComparison_read21 s₀ t rfl hs q
        (cls (mappingCone (Table.post Z t.f)) 0 p.x)).trans (nativeMarkedIdCheck21 t p),
      (nativeMarkedComparison_read21 t s₀ rfl ht p
        (cls (mappingCone (Table.post C t.f)) 0 q.x)).trans (nativeMarkedIdCheck21 s₀ q)⟩

#print axioms nativeMarkedComparison_read21
#print axioms nativeMarkedComparison_middle21
#print axioms nativeMarkedComparison_inverses21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
