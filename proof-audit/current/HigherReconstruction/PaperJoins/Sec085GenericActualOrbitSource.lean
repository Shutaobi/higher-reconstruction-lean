import HigherReconstruction.D5GeoKernelChoice
import HigherReconstruction.D5GeoKernelEquiv
import HigherReconstruction.PaperJoins.Sec085DirectActualAllMarkingsOwnMinimalTernary

/-! The bare orbit datum of ONE literal source. It retains its own h-adjoined
algebra, ordinary pack, support, balanced choice and actual duality
coefficient. It needs no legacy geometric MarkedData, independent mark,
or NCCR assumption. Work on two such already typed packets without
re-elaborating their concrete derived quotients in a pair's header. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.First
open HHPrimitive HHPrimitive.COS PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
open ResidueDual Series FixedPhi.Ordinary IsLocalRing
attribute [local instance] Series.isLocal Series.isNoetherian
universe u
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

structure ActualOrbitSource85 (k : Type u) [Field k] where
  Λ : Type u
  [ring : Ring Λ]
  [alg : Algebra k Λ]
  W : HAdjoin.Data k Λ
  [nt : Nontrivial W.words.fragment.H0]
  pack : Pack k W.words.fragment.H0
  support : ResidueDual.Chart k pack.R
  choice : (balanced W).Choice
  dual : ResidueDual.Chart.Duality pack.chart support (Kernel.actions choice)

attribute [instance] ActualOrbitSource85.ring ActualOrbitSource85.alg ActualOrbitSource85.nt

namespace ActualOrbitSource85
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  (F : Pack k W.words.fragment.H0) (P : ResidueDual.Chart k F.R)
  (v : (balanced W).Choice) (p : ResidueDual.Chart.Duality F.chart P (Kernel.actions v))

def ofData : ActualOrbitSource85 k where
  Λ := Λ
  ring := inferInstance
  alg := inferInstance
  W := W
  nt := inferInstance
  pack := F
  support := P
  choice := v
  dual := p

variable (X : ActualOrbitSource85 k)

def Ordinary : Type u := X.W.words.fragment.H0

instance ordinaryRing : Ring X.Ordinary := by
  unfold Ordinary
  infer_instance

instance ordinaryAlgebra : Algebra k X.Ordinary := by
  unfold Ordinary
  infer_instance

def Window : AlgebraDG k := window X.W

def line {R : Type u} [Ring R] [Algebra k R] (J : Pack k R)
    (α : X.Ordinary ≃ₐ[k] R) : First.Subs J :=
  First.line X.W X.pack X.dual X.choice J α

theorem everyMarkingSameOrbit {R : Type u} [Ring R] [Algebra k R] (J : Pack k R)
    (α γ : X.Ordinary ≃ₐ[k] R) :
    First.family J (X.line J α) = First.family J (X.line J γ) :=
  First.originalOrbitIndependentOfEveryMarking85 X.W X.pack X.dual X.choice J α γ

variable (Y : ActualOrbitSource85 k)

theorem markEqualityGivesWindow {R : Type u} [Ring R] [Algebra k R] (J : Pack k R)
    (α : X.Ordinary ≃ₐ[k] R) (δ : Y.Ordinary ≃ₐ[k] R)
    (β : R ≃ₐ[k] R)
    (e : First.move J β (X.line J α) = Y.line J δ) :
    Nonempty (COS.Zigzag X.Window Y.Window) := by
  obtain ⟨z,_⟩ := (First.kernel_window X.W Y.W X.pack Y.pack
    (P:=X.support) (Q:=Y.support) (s:=X.choice) (r:=Y.choice)
    X.dual Y.dual X.choice Y.choice J α δ β).mp e
  exact ⟨z⟩

theorem crossNoEqualMark (none : IsEmpty (COS.Zigzag X.Window Y.Window))
    {R : Type u} [Ring R] [Algebra k R] (J : Pack k R)
    (α : X.Ordinary ≃ₐ[k] R) (δ : Y.Ordinary ≃ₐ[k] R) (β : R ≃ₐ[k] R) :
    First.move J β (X.line J α) ≠ Y.line J δ := by
  intro e
  obtain ⟨z⟩ := markEqualityGivesWindow X Y J α δ β e
  exact none.false z

theorem crossDisjoint (none : IsEmpty (COS.Zigzag X.Window Y.Window))
    {R : Type u} [Ring R] [Algebra k R] (J : Pack k R)
    (α : X.Ordinary ≃ₐ[k] R) (δ : Y.Ordinary ≃ₐ[k] R) :
    Disjoint (First.family J (X.line J α)) (First.family J (Y.line J δ)) := by
  apply (First.family_disjoint J).mpr
  rintro ⟨β,e⟩
  exact crossNoEqualMark X Y none J α δ β e

end ActualOrbitSource85
#print axioms ActualOrbitSource85.ofData
#print axioms ActualOrbitSource85.line
#print axioms ActualOrbitSource85.markEqualityGivesWindow
#print axioms ActualOrbitSource85.everyMarkingSameOrbit
#print axioms ActualOrbitSource85.crossNoEqualMark
#print axioms ActualOrbitSource85.crossDisjoint
end HigherReconstruction.D5Contact.Formal.Geometry.First
end
