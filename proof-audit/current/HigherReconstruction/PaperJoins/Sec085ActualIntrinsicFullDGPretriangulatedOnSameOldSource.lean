import HigherReconstruction.DiagonalBRTVNativeTestPeriodicHull21
import HigherReconstruction.DiagonalBRTVTableHomLiftPreForward31
import HigherReconstruction.DiagonalPeriodCohom
import HigherReconstruction.HHPeriodIntrinsic

/-! The intrinsic full dg subcategory used in the physical Booth word
quotient is actually pretriangulated when the ambient *dg* source is.
No identification of the old arbitrary Dist with the dg cone relation:
the object predicate is determined solely by the individual graded
Hom groups, while the cone/retract proof runs on the constructed native
triangle of every literal representing dg Test. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u v
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 750000
variable {k : Type u} [Field k] {O : Type v}
variable {C : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C]

private theorem lowHomVanishingPassesThroughGradeEquivs85
    {A B : HigherReconstruction.Periodic.Cat.{u} O} (X Y : O)
    (e : ∀ n, A.W X Y n ≃+ B.W X Y n) (h : A.Bounded X Y) : B.Bounded X Y := by
  obtain ⟨N,hn⟩ := h
  refine ⟨N,?_⟩
  intro n hN a ha
  let b : A.W X Y n := (e n).symm ⟨a,ha⟩
  have hb : b = 0 := Subtype.ext (hn n hN b.val b.property)
  have out : (⟨a,ha⟩ : B.W X Y n) = 0 :=
    ((e n).apply_symm_apply ⟨a,ha⟩).symm.trans
      ((congrArg (fun t => e n t) hb).trans (map_zero (e n)))
  exact congrArg Subtype.val out

/-- Intrinsicity does not see extra ungraded arrows. It sees literally
all and only the low-degree groups of the same source and target. -/
theorem actualIntrinsicOfOldWorldIffSameNativeTable85 (A : DG k C) (Y : O) :
    C.Intrinsic Y ↔ (actualNativeTestPeriodicCat31 A.chain.table).Intrinsic Y := by
  let e (X : O) (n : ℤ) :
      C.W X Y n ≃+ (actualNativeTestPeriodicCat31 A.chain.table).W X Y n :=
    ((A.cohom X Y n).symm.trans
      (LinearEquiv.ofBijective (A.chain.changeH X Y n) (A.chain.changeH_bij X Y n)).symm).toAddEquiv.trans
        (actualNativeTestPeriodicGrade31 A.chain.table X Y n)
  constructor
  · intro h X
    exact lowHomVanishingPassesThroughGradeEquivs85 X Y (e X) (h X)
  · intro h X
    exact lowHomVanishingPassesThroughGradeEquivs85 X Y (fun n => (e X n).symm) (h X)

/-- Restrict actual shift witnesses and each individual represented
cone to the native thick labels. The representing map is untouched. -/
theorem actualFullOnNativeThickLabelsIsPretriangulated85 (T : Table.{u,u,v} k O)
    (P : O → Prop) (th : (actualNativeTestPeriodicCat31 T).Thick P)
    (pre : T.Pretriangulated) :
    (T.full (fun X : Subtype P => X.val)).Pretriangulated := by
  constructor
  · intro X n
    obtain ⟨Y,a,b,ha,hb⟩ := pre.1 X.val n
    obtain ⟨i,hi,r,hr,ir⟩ := (nativeTestPeriodicGrSplit21 T Y X.val n).mp ⟨a,b,ha⟩
    exact ⟨⟨Y,th.split hi hr ir X.property⟩,a,b,ha,hb⟩
  · intro X Y f
    let f₀ : T.ZMap X.val Y.val 0 := f
    obtain ⟨Z,c,hf,hc⟩ := pre.2 X.val Y.val f₀
    have hz : P Z := th.cone (nativeTestPeriodicTriangle21 c hc) X.property Y.property
    exact ⟨⟨Z,hz⟩,⟨c.f,c.i,c.h,c.dh⟩,hf,fun V => hc V.val⟩

/-- On the actual intrinsic predicate of the old source, not a new
choice of the kernels to kill. No ConeConvention is assumed. -/
theorem actualOldIntrinsicFullDGIsPretriangulated85 (A : DG k C) (pre : A.chain.table.Pretriangulated) :
    (A.chain.table.full (fun X : Subtype C.Intrinsic => X.val)).Pretriangulated := by
  let V := actualNativeTestPeriodicCat31 A.chain.table
  have et (Y : O) : C.Intrinsic Y ↔ V.Intrinsic Y :=
    actualIntrinsicOfOldWorldIffSameNativeTable85 A Y
  have th : V.Thick C.Intrinsic := by
    constructor
    · intro X Y n i p hi hp ir hY
      exact (et X).mpr (V.intrinsic_thick.split hi hp ir ((et Y).mp hY))
    · intro X Y Z a b c tri hX hY
      exact (et Z).mpr (V.intrinsic_thick.cone tri ((et X).mp hX) ((et Y).mp hY))
  exact actualFullOnNativeThickLabelsIsPretriangulated85 A.chain.table C.Intrinsic th pre

/-- This is precisely the markedPre parameter for Drinfeld 3.4 on the
genuine sized finite-word quotient of this very per dg source. -/
theorem actualLiftedOldIntrinsicFullDGIsPretriangulated85 (A : DG k C)
    (pre : A.chain.table.Pretriangulated) :
    ((TableHomLift31.liftTable A.chain.table).full
      (fun X : Subtype C.Intrinsic => X.val)).Pretriangulated :=
  TableHomLift31.liftTable_pretriangulated31 (actualOldIntrinsicFullDGIsPretriangulated85 A pre)

#print axioms actualIntrinsicOfOldWorldIffSameNativeTable85
#print axioms actualFullOnNativeThickLabelsIsPretriangulated85
#print axioms actualOldIntrinsicFullDGIsPretriangulated85
#print axioms actualLiftedOldIntrinsicFullDGIsPretriangulated85
end HigherReconstruction.Periodic.Cat.DG
end