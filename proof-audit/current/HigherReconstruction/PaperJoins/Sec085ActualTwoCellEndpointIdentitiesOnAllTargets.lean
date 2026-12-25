import HigherReconstruction.PaperJoins.Sec085StrictPushActualTwoCellConeHomotopies

/-! For an arbitrary dg category, finite homotopy-inverse evidence for
a two-cell cone has explicit coordinate identities over *every* object.
No input asserts that the Test already represents or that W lies in
the image of a functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTower DiagonalTriangle DiagonalWeights DiagonalClasses
universe u v w
variable {k : Type u} [Field k] {O : Type w} {S : Table.{u,v,w} k O}
  {X Y Z W : O} (s : S.Test X Y Z)
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 750000

theorem actualTwoCellRightAdd85 {V : O} {p q n : ℤ} (e : p+q=n)
    (l : (nativeTestConeDual21 s V).X p) (a b : (S.hom W V).X q) :
    actualNativeTestConeRightRaw31 s e l (a+b) =
      actualNativeTestConeRightRaw31 s e l a + actualNativeTestConeRightRaw31 s e l b :=
  Prod.ext (map_add _ _ _) (map_add _ _ _)

theorem actualTwoCellRightNeg85 {V : O} {p q n : ℤ} (e : p+q=n)
    (l : (nativeTestConeDual21 s V).X p) (a : (S.hom W V).X q) :
    actualNativeTestConeRightRaw31 s e l (-a) = -actualNativeTestConeRightRaw31 s e l a :=
  Prod.ext (map_neg _ _) (map_neg _ _)

theorem actualTwoCellOriginalGeneratorExpansion85 (n : ℤ) (z : (nativeTestConeDual21 s W).X n) :
    actualNativeTestConeRightRaw31 s (zero_add n) (actualNativeTestConeYGen31 s) z.1 +
      actualNativeTestConeRightRaw31 s (show (-1:ℤ)+(n+1)=n by omega) (actualNativeTestConeXGen31 s) z.2 = z := by
  apply Prod.ext
  · change S.m (zero_add n) (S.id Y) z.1 +
      S.m (show (-1:ℤ)+(n+1)=n by omega) (0 : (S.hom X Y).X (-1)) z.2 = z.1
    rw [map_zero,LinearMap.zero_apply,add_zero,(S.unit z.1).1]
  · change S.m (show (0+1:ℤ)+n=n+1 by omega) (0 : (S.hom Y X).X (0+1)) z.1 +
      S.m (zero_add (n+1)) (S.id X) z.2 = z.2
    rw [map_zero,LinearMap.zero_apply,zero_add,(S.unit z.2).1]

variable (r : NativeTwoCellConeHomotopies85 s)

theorem actualTwoCellInverseCommutesD85 (n : ℤ) (x : (S.hom W Z).X n) :
    (nativeTestConeDual21 s W).d n (actualNativeTestConeRightRaw31 s (zero_add n) r.w.x.val x) =
      actualNativeTestConeRightRaw31 s (zero_add (n+1)) r.w.x.val ((S.hom W Z).d n x) := by
  have h0 : (nativeTestConeDual21 s Z).d 0 r.w.x.val = 0 := r.w.x.property
  rw [actualNativeTestConeRightRaw_d21 s (zero_add n) r.w.x.val x,h0,
    actualNativeTestConeRightRaw_zeroLeft21,zero_add]
  rfl

theorem actualTwoCellYBoundaryComposed85 (n : ℤ) (b : (S.hom W Y).X n) :
    actualNativeTestConeRightRaw31 s (zero_add n) ((nativeTestConeDual21 s Y).d (-1) r.a) b =
    actualNativeTestConeRightRaw31 s (zero_add n) r.w.x.val (S.m (zero_add n) s.i.val b) -
      actualNativeTestConeRightRaw31 s (zero_add n) (actualNativeTestConeYGen31 s) b := by
  rw [r.da]
  change actualNativeTestConeRightRaw31 s (zero_add n)
    (actualNativeTestConeRightRaw31 s (zero_add (0:ℤ)) r.w.x.val s.i.val - actualNativeTestConeYGen31 s) b = _
  rw [actualNativeTestConeRightRaw_subLeft21,
    actualNativeTestConeRightRaw_assoc31 s (zero_add (0:ℤ)) (zero_add n) (zero_add n) (zero_add n)]

theorem actualTwoCellXBoundaryComposed85 (n : ℤ) (b : (S.hom W X).X (n+1)) :
    actualNativeTestConeRightRaw31 s (show (-1:ℤ)+(n+1)=n by omega) ((nativeTestConeDual21 s X).d (-2) r.h) b =
      actualNativeTestConeRightRaw31 s (zero_add n) r.w.x.val
        (S.m (show (-1:ℤ)+(n+1)=n by omega) s.h b) -
      actualNativeTestConeRightRaw31 s (show (-1:ℤ)+(n+1)=n by omega) (actualNativeTestConeXGen31 s) b -
      actualNativeTestConeRightRaw31 s (show (-1:ℤ)+(n+1)=n by omega) r.a
        (S.m (zero_add (n+1)) s.f.val b) := by
  let e : (-1:ℤ)+(n+1)=n := by omega
  rw [r.dh]
  change actualNativeTestConeRightRaw31 s e
    (actualNativeTestConeRightRaw31 s (zero_add (-1:ℤ)) r.w.x.val s.h -
      actualNativeTestConeXGen31 s - actualNativeTestConeRightRaw31 s (add_zero (-1:ℤ)) r.a s.f.val) b = _
  rw [actualNativeTestConeRightRaw_subLeft21,actualNativeTestConeRightRaw_subLeft21,
    actualNativeTestConeRightRaw_assoc31 s (zero_add (-1:ℤ)) e e (zero_add n),
    actualNativeTestConeRightRaw_assoc31 s (add_zero (-1:ℤ)) e (zero_add (n+1)) e]

theorem actualTwoCellSectionGivesAllSurjectiveCycles85 (n : ℤ)
    (z : (S.hom W Z).X (n+1)) (dz : (S.hom W Z).d (n+1) z = 0) :
    (s.check W).app (n+1) (actualNativeTestConeRightRaw31 s (zero_add (n+1)) r.w.x.val z) +
      (S.hom W Z).d n (S.m (show (-1:ℤ)+(n+1)=n by omega) r.w.b z) = z := by
  let e : (-1:ℤ)+(n+1)=n := by omega
  let db : (S.hom Z Z).X 0 := (S.hom Z Z).d (-1) r.w.b
  have h : (s.check Z).app 0 r.w.x.val + db = S.id Z := r.w.eq
  have dh := nativeTestDual_comp_dClosedRight21 (L:=S) e r.w.b (⟨z,dz⟩ : S.ZMap W Z (n+1))
  calc
    _ = S.m (zero_add (n+1)) ((s.check Z).app 0 r.w.x.val) z +
        S.m (zero_add (n+1)) db z :=
      congrArg₂ HAdd.hAdd (actualNativeTestConeRightRaw_eval31 s (zero_add (n+1)) r.w.x.val z) dh
    _ = S.m (zero_add (n+1)) ((s.check Z).app 0 r.w.x.val + db) z := by
      rw [map_add,LinearMap.add_apply]
    _ = _ := by rw [h,(S.unit z).1]

#print axioms actualTwoCellOriginalGeneratorExpansion85
#print axioms actualTwoCellYBoundaryComposed85
#print axioms actualTwoCellXBoundaryComposed85
#print axioms actualTwoCellSectionGivesAllSurjectiveCycles85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end