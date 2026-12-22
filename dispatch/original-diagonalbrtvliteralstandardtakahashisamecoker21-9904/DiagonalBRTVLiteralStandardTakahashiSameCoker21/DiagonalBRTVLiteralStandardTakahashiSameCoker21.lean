import HigherReconstruction.DiagonalBRTVLiteralStandardConeClosureNonfreeForward21
import HigherReconstruction.DiagonalBRTVLiteralEntryCokDepth31
import HigherReconstruction.DiagonalSelectedTwAllCM

/-! Pull the genuine stable-MCM thick classification back through the
same literal Coker. The three named geometric inputs are kept separate
from the internal construction: the Bergh–Jørgensen 3.5/Buchweitz 4.4.1
triangle equivalence on the literal Coker labels, geometric TR3, and
the Takahashi 6.6/6.8 classification on those finite MCM labels.

The native source cones and thick reflection are proved here. No
Takahashi order for the native category is an input. The named
comparison is not constructed by declaring native Test to be geometric. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita SYStalk.OmegaCup31
open HigherReconstruction.Periodic
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open DiagonalClasses (exacts)
universe u w

private abbrev literalCokerOrderTable21 (k : Type u) [Field k] {I : Type u}
    (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg

private theorem nativeTestPeriodicConesOfChosen21
    {k : Type u} [Field k] {W : Type w} (L : Table.{u,u,w} k W)
    (cone : ∀ {Q T : W}, L.ZMap Q T 0 → W)
    (hCone : ∀ {Q T : W} (f : L.ZMap Q T 0), Table.HasCone f (cone f)) :
    (actualNativeTestPeriodicCat31 L).Cones := by
  intro Q T b hb
  let C := actualNativeTestPeriodicCat31 L
  let b₀ : C.W Q T 0 := ⟨b,hb⟩
  let e := actualNativeTestPeriodicGrade31 L Q T 0
  obtain ⟨x,hx⟩ := e.surjective b₀
  obtain ⟨f,hf⟩ := (exacts (L.hom Q T) 0).mkQ_surjective x
  let Z : W := cone f
  obtain ⟨t,hfirst,ht⟩ := hCone f
  have hclass : Table.degreeZero t.f = x :=
    (congrArg (fun z : L.ZMap Q T 0 => Table.degreeZero z) hfirst).trans hf
  have hhead : (e (Table.degreeZero t.f)).val = b :=
    (congrArg (fun z : L.Hom Q T 0 => (e z).val) hclass).trans (congrArg Subtype.val hx)
  let b₁ : C.Hom T Z := (actualNativeTestPeriodicGrade31 L T Z 0 (Table.degreeZero t.i)).val
  let b₂ : C.Hom Z Q :=
    (actualNativeTestPeriodicGrade31 L Z Q 1 (actualNativeTestConnectingClass31 t ht)).val
  exact ⟨Z,b₁,b₂,hhead ▸ nativeTestPeriodicTriangle21 t ht⟩

theorem literalStandardNativeTestCones21
    (k : Type u) [Field k] {I : Type u} (F : P k I) :
    (actualNativeTestPeriodicCat31 (literalCokerOrderTable21 k F)).Cones :=
  nativeTestPeriodicConesOfChosen21 (literalCokerOrderTable21 k F)
    (fun {_ _} f => Z2.literalStandardConeOfClosed21 (algebraMap k (P k I)) f)
    (fun {_ _} f => Z2.literalStandardCone_hasCone21 (algebraMap k (P k I)) f)

variable (k : Type) [Field k] {I R : Type} [Fintype I] [CommRing R] [Algebra k R]
    [IsLocalRing R] {F : P k I} (s : Fibre k R F)

def literalEntryCokerStableCMObject21
    (a : Affine F) (d : ℕ) (hBase : Depth.AtLeast R R d) (U : Z2.Label F) :
    _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects R d :=
  ⟨s.entryCok U.down, s.literalEntryCokDepth31 a U.down d hBase⟩

local notation "ℒ" => literalCokerOrderTable21 k F
local notation "C₀" => actualNativeTestPeriodicCat31 (ℒ)

theorem literalStandardConeClosure_of_sameCokerGeometricThick21
    (a : Affine F) (d : ℕ) (hBase : Depth.AtLeast R R d)
    {G : HigherReconstruction.Periodic.Cat.{0} (_root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects R d)}
    (cokerFun : HigherReconstruction.Periodic.Cat.Functor (C₀) G (literalEntryCokerStableCMObject21 k s a d hBase))
    (hEq : cokerFun.Equivalence) (fill : G.Fill)
    {U V : Z2.Label F}
    (h : G.thickOf (literalEntryCokerStableCMObject21 k s a d hBase U)
      (literalEntryCokerStableCMObject21 k s a d hBase V)) :
    literalStandardConeClosure21 k U V := by
  let M := literalEntryCokerStableCMObject21 k s a d hBase
  have hNative : (C₀).thickOf U V := by
    intro Pred closed hU
    have hTrans : G.Thick (HigherReconstruction.Periodic.Cat.Functor.Transport G M Pred) :=
      HigherReconstruction.Periodic.Cat.Functor.Equivalence.transport_thick
        (F:=cokerFun) (P:=Pred) hEq (literalStandardNativeTestCones21 k F) fill closed
    have hStart : HigherReconstruction.Periodic.Cat.Functor.Transport G M Pred (M U) :=
      ⟨U,hU,⟨HigherReconstruction.Periodic.Cat.Iso.refl G (M U)⟩⟩
    obtain ⟨Z,hZ,⟨iso⟩⟩ := h _ hTrans hStart
    exact hEq.1.split closed hZ iso.symm.grade iso.symm.cog iso.symm.left
  exact (Z2.literalNativeHull_iff_standardCones21 (algebraMap k (P k I)) U V).mp
    ((nativeTestPeriodicHull_iff_thick21 (ℒ) U V).mpr hNative)

theorem literalStandardTakahashi_of_sameCokerNamed21 [IsNoetherianRing R]
    (a : Affine F) (d : ℕ) (hBase : Depth.AtLeast R R d)
    {G : HigherReconstruction.Periodic.Cat.{0} (_root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects R d)}
    (cokerFun : HigherReconstruction.Periodic.Cat.Functor (C₀) G (literalEntryCokerStableCMObject21 k s a d hBase))
    (hEq : cokerFun.Equivalence) (fill : G.Fill)
    (tak : _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Classification G) :
    LiteralStandardTakahashiPublished21 k s := by
  let M := literalEntryCokerStableCMObject21 k s a d hBase
  intro U V
  constructor
  · exact literalStandardConeClosure_nonfreeSubset21 (s:=s) a
  · intro sub
    have hCokerSupport :
        Support.nonfree R (s.entryCok V.down).M ⊆ Support.nonfree R (s.entryCok U.down).M := sub
    have hGeom : G.thickOf (M U) (M V) :=
      (_root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.two tak (M U) (M V)).mpr hCokerSupport
    exact literalStandardConeClosure_of_sameCokerGeometricThick21
      k s a d hBase cokerFun hEq fill hGeom

#print axioms literalStandardNativeTestCones21
#print axioms literalEntryCokerStableCMObject21
#print axioms literalStandardConeClosure_of_sameCokerGeometricThick21
#print axioms literalStandardTakahashi_of_sameCokerNamed21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
