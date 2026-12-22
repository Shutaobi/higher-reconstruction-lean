import HigherReconstruction.PeifferCountUnary

/-! # The data on one side of a common minimal comparison.
The inverse matrix on cohomology is chosen here over the original field.
After scalar change this *same* matrix works, without requiring a tensor
product formula for periodized completed endomorphism algebras. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open scoped Classical
universe u v w z
variable {k : Type u} {K : Type v} [Field k] [Field K] {I : Type w} [Fintype I]
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3600
open BarTriangular BarVariation BarCoderivation
variable {J : ℤ → Type} {b : I → P k I} {e : Bool}
  {m : Ops k (Sigma J)} {F : Rows k I (Sigma J)}

structure SideData (k I : Type*) [Field k] [Fintype I] (e : Bool) (J : ℤ → Type) where
  f : P k I
  b : I → P k I
  out : Rows k I (Sigma J)
  inv : Witness k I e J

namespace SideData
variable (D : SideData k I e J)

def change (ι : k →+* K) : SideData K I e J :=
  ⟨MvPowerSeries.map ι D.f,columns ι D.b,changeRows ι D.out,changeWitness ι D.inv⟩

variable [∀ n, Fintype (J n)]
structure Valid (m : Ops k (Sigma J)) : Prop where
  split : Splits D.f D.b
  deep : HExt.Deep D.b
  morphism : Taylor D.b e (susp J) m D.out
  inverse : Good e D.out D.inv

theorem valid_iff (ι : k →+* K) :
    (D.change ι).Valid (ops ι m) ↔ D.Valid m := by
  constructor
  · intro v
    exact ⟨(split_iff ι _ _).mp v.split,(deep_iff ι _).mp v.deep,(taylor_iff ι).mp v.morphism,
      (good_iff ι _).mp v.inverse⟩
  · intro v
    exact ⟨(split_iff ι _ _).mpr v.split,(deep_iff ι _).mpr v.deep,(taylor_iff ι).mpr v.morphism,
      (good_iff ι _).mpr v.inverse⟩

theorem cover : Cover (fun L : Subfield k => ∃ D₀ : SideData L I e J,
    D₀.change L.subtype = D) := by
  refine Cover.imp (((Cover.series D.f).both (Cover.columns D.b)).both
    ((Cover.outputs D.out).both (Cover.inverses D.inv))) ?_
  rintro L ⟨⟨⟨f,hf⟩,⟨b,hb⟩⟩,⟨⟨r,hr⟩,⟨N,hN⟩⟩⟩
  refine ⟨⟨f,b,r,N⟩,?_⟩
  dsimp only [change]
  rw [hf,hb,hr,hN]
end SideData

variable [∀ n, Fintype (J n)]
def HasMap (e : Bool) (b : I → P k I) (m : Ops k (Sigma J)) (hm : Minimal (susp J) m) :
    Prop :=
  ∃ (F : Rows k I (Sigma J)) (t : Taylor b e (susp J) m F),
    ∀ n, Function.Bijective (t.onClasses hm n)

theorem HasMap.make {f : P k I} (sp : Splits f b) (h : HExt.Deep b)
    (hm : Minimal (susp J) m) (r : HasMap e b m hm) :
    ∃ D : SideData k I e J, D.f = f ∧ D.b = b ∧ D.Valid m := by
  obtain ⟨F,t,hF⟩ := r
  obtain ⟨N,hN⟩ := (t.quasi_iff hm h.clean).mp hF
  exact ⟨⟨f,b,F,N⟩,rfl,rfl,sp,h,t,hN⟩

theorem SideData.Valid.quasi {D : SideData k I e J} (v : D.Valid m)
    (hm : Minimal (susp J) m) : HasMap e D.b m hm :=
  ⟨D.out,v.morphism,(v.morphism.quasi_iff hm v.deep.clean).mpr ⟨D.inv,v.inverse⟩⟩

#print axioms SideData.cover
#print axioms SideData.valid_iff
#print axioms HasMap.make
#print axioms SideData.Valid.quasi

end HigherReconstruction.ContactDescent.Small

