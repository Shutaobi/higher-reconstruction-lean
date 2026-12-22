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
universe u

private abbrev literalCokerOrderTable21 (k : Type u) [Field k] {I : Type u}
    (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg

section NativeCones
variable (k : Type u) [Field k] {I : Type u} (F : P k I)
local notation "ℒ" => literalCokerOrderTable21 k F
local notation "C₀" => actualNativeTestPeriodicCat31 (ℒ)

theorem literalStandardNativeTestCones21 : (C₀).Cones := by
  intro Q T b hb
  let b₀ : (C₀).W Q T 0 := ⟨b,hb⟩
  let e := actualNativeTestPeriodicGrade31 (ℒ) Q T 0
  obtain ⟨x,hx⟩ := e.surjective b₀
  obtain ⟨f,hf⟩ := (exacts ((ℒ).hom Q T) 0).mkQ_surjective x
  let f₀ : (ℒ).ZMap Q T 0 := f
  let phi := algebraMap k (P k I)
  let Z : Z2.Label F := Z2.literalStandardConeOfClosed21 phi f₀
  let t : (ℒ).Test Q T Z := Z2.literalStandardTestOfClosed21 phi f₀
  have ht : t.represents := Z2.literalStandardTestOfClosed_represents21 phi f₀
  have hfirst : t.f = f₀ := Z2.literalStandardTestOfClosed_first21 phi f₀
  have hclass : Table.degreeZero t.f = x :=
    (congrArg (fun z : (ℒ).ZMap Q T 0 => Table.degreeZero z) hfirst).trans hf
  have hhead : (e (Table.degreeZero t.f)).val = b :=
    (congrArg (fun z : (ℒ).Hom Q T 0 => (e z).val) hclass).trans (congrArg Subtype.val hx)
  let b₁ : (C₀).Hom T Z := (actualNativeTestPeriodicGrade31 (ℒ) T Z 0 (Table.degreeZero t.i)).val
  let b₂ : (C₀).Hom Z Q := (actualNativeTestPeriodicGrade31 (ℒ) Z Q 1 (actualNativeTestConnectingClass31 t ht)).val
  exact ⟨Z,b₁,b₂,hhead ▸ nativeTestPeriodicTriangle21 t ht⟩

end NativeCones

variable (k : Type) [Field k] {I R : Type} [Fintype I] [CommRing R] [Algebra k R]
    [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
    (d : ℕ) (hBase : Depth.AtLeast R R d)

def literalEntryCokerStableCMObject21 (U : Z2.Label F) : _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects R d :=
  ⟨s.entryCok U.down, s.literalEntryCokDepth31 a U.down d hBase⟩

local notation "ℒ" => literalCokerOrderTable21 k F
local notation "C₀" => actualNativeTestPeriodicCat31 (ℒ)
local notation "MCM₀" => literalEntryCokerStableCMObject21 k s a d hBase

variable {G : HigherReconstruction.Periodic.Cat.{0} (_root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects R d)}
    (cokerFun : HigherReconstruction.Periodic.Cat.Functor (C₀) G (MCM₀))

theorem literalStandardConeClosure_of_sameCokerGeometricThick21
    (hEq : cokerFun.Equivalence) (fill : G.Fill)
    {U V : Z2.Label F} (h : G.thickOf (MCM₀ U) (MCM₀ V)) :
    literalStandardConeClosure21 k U V := by
  have hNative : (C₀).thickOf U V := by
    intro Pred closed hU
    have hTrans := hEq.transport_thick (literalStandardNativeTestCones21 k F) fill closed
    have hStart : HigherReconstruction.Periodic.Cat.Functor.Transport G (MCM₀) Pred (MCM₀ U) :=
      ⟨U,hU,⟨HigherReconstruction.Periodic.Cat.Iso.refl G (MCM₀ U)⟩⟩
    obtain ⟨Z,hZ,⟨iso⟩⟩ := h _ hTrans hStart
    exact hEq.1.split closed hZ iso.symm.grade iso.symm.cog iso.symm.left
  exact (Z2.literalNativeHull_iff_standardCones21 (algebraMap k (P k I)) U V).mp
    ((nativeTestPeriodicHull_iff_thick21 (ℒ) U V).mpr hNative)

theorem literalStandardTakahashi_of_sameCokerNamed21 [IsNoetherianRing R]
    (hEq : cokerFun.Equivalence) (fill : G.Fill) (tak : _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Classification G) :
    LiteralStandardTakahashiPublished21 k s := by
  intro U V
  constructor
  · exact literalStandardConeClosure_nonfreeSubset21 (s:=s) a
  · intro sub
    have hCokerSupport :
        Support.nonfree R (s.entryCok V.down).M ⊆ Support.nonfree R (s.entryCok U.down).M := sub
    have hGeom : G.thickOf (MCM₀ U) (MCM₀ V) :=
      (_root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.two tak (MCM₀ U) (MCM₀ V)).mpr hCokerSupport
    exact literalStandardConeClosure_of_sameCokerGeometricThick21
      k s a d hBase cokerFun hEq fill hGeom

#print axioms literalStandardNativeTestCones21
#print axioms literalEntryCokerStableCMObject21
#print axioms literalStandardConeClosure_of_sameCokerGeometricThick21
#print axioms literalStandardTakahashi_of_sameCokerNamed21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
