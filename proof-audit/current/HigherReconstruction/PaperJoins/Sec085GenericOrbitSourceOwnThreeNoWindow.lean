import HigherReconstruction.PaperJoins.Sec085GenericActualOrbitSource
import HigherReconstruction.PaperJoins.Sec085OriginalNoFirstWindowFromNoFull
import HigherReconstruction.PaperJoins.Sec085OrdinaryActualH0FiniteFromOwnQuotient

/-! Package the ordinary base of one already typed orbit source, its true
dimension-three data and residue. This allows the no-first-window lemma
to use only abstract packet projections; no paired concrete derived
quotient or concrete ring instance is inferred at its header. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.First
open HHPrimitive HHPrimitive.COS PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
open ResidueDual Series FixedPhi.Ordinary IsLocalRing
attribute [local instance] Series.isLocal Series.isNoetherian
universe u
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

namespace ActualOrbitSource85
variable {k : Type u} [Field k] (X : ActualOrbitSource85 k)

def Full : AlgebraDG k := full X.W

structure ThreeInput where
  T : Type u
  [baseRing : CommRing T]
  [ground : Algebra k T]
  [toOrdinary : Algebra T X.Ordinary]
  [tower : IsScalarTower k T X.Ordinary]
  [noetherian : IsNoetherianRing T]
  [finite : Module.Finite T X.Ordinary]
  [localRing : IsLocalRing T]
  [complete : IsAdicComplete (maximalIdeal T) T]
  data : COS.ThreeData (presentation X.W)
  residue : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))

attribute [instance] ThreeInput.baseRing ThreeInput.ground ThreeInput.toOrdinary
  ThreeInput.tower ThreeInput.noetherian ThreeInput.finite ThreeInput.localRing ThreeInput.complete

namespace ThreeInput
variable {X}
variable {T : Type u} [CommRing T] [Algebra k T] [Algebra T X.Ordinary]
  [IsScalarTower k T X.Ordinary] [IsNoetherianRing T] [Module.Finite T X.Ordinary]
  [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T]

def ofData (a : COS.ThreeData (presentation X.W))
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) : ThreeInput X where
  T := T
  baseRing := inferInstance
  ground := inferInstance
  toOrdinary := inferInstance
  tower := inferInstance
  noetherian := inferInstance
  finite := inferInstance
  localRing := inferInstance
  complete := inferInstance
  data := a
  residue := res

end ThreeInput

section OfOwnQuotient
variable {Λ T : Type u} [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  (F : Pack k W.words.fragment.H0) (P : ResidueDual.Chart k F.R)
  (v : (balanced W).Choice) (p : ResidueDual.Chart.Duality F.chart P (Kernel.actions v))
  [CommRing T] [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ]
  [IsNoetherianRing T] [Module.Finite T Λ] [IsLocalRing T]
  [IsAdicComplete (maximalIdeal T) T]

def threeInputOfOwnQuotient (a : COS.ThreeData (presentation W))
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    ThreeInput (ofData W F P v p) := by
  letI : Algebra T (ofData W F P v p).Ordinary :=
    (inferInstance : Algebra T W.words.fragment.H0)
  letI : IsScalarTower k T (ofData W F P v p).Ordinary :=
    (inferInstance : IsScalarTower k T W.words.fragment.H0)
  letI : Module.Finite T (ofData W F P v p).Ordinary :=
    First.ordinaryActualH0FiniteFromOwnQuotient85 (T:=T) W
  exact ThreeInput.ofData (T:=T) a res
end OfOwnQuotient

variable (Y : ActualOrbitSource85 k)

theorem noWindowFromOwnFull85
    (a : ThreeInput X) (b : ThreeInput Y)
    (base : Block.RootCondition k)
    (cos : COS.HasEnvelope a.data.M a.data.m)
    (none : IsEmpty (COS.Zigzag X.Full Y.Full)) :
    IsEmpty (COS.Zigzag X.Window Y.Window) := by
  letI : Algebra a.T X.W.words.fragment.H0 := a.toOrdinary
  letI : IsScalarTower k a.T X.W.words.fragment.H0 := a.tower
  letI : Module.Finite a.T X.W.words.fragment.H0 := a.finite
  exact First.noOriginalWindowOfNoFull85 (T:=a.T)
    X.W Y.W a.data b.data base a.residue cos none

end ActualOrbitSource85
#print axioms ActualOrbitSource85.Full
#print axioms ActualOrbitSource85.ThreeInput.ofData
#print axioms ActualOrbitSource85.threeInputOfOwnQuotient
#print axioms ActualOrbitSource85.noWindowFromOwnFull85
end HigherReconstruction.D5Contact.Formal.Geometry.First
end
