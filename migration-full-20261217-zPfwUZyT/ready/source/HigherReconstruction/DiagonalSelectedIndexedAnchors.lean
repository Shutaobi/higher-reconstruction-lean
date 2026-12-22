import HigherReconstruction.DiagonalSelectedUnitPacket
import HigherReconstruction.PeifferCountArrow
import HigherReconstruction.HHBarKoszulClass
import HigherReconstruction.DiagonalEnhancementHom
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
open Characteristic.Unfold Characteristic.K Characteristic.K.HExt.KoszulModel
open DiagonalTower DiagonalClasses DiagonalEnriched
variable {k : Type} [Field k] {A : Type}
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 5000

/-- The literal homogeneous vector space of the minimal table, in actual
cohomological degree n (stored suspended labels have degree n-1). -/
def zeroCode (k : Type) [Field k] (g : A → ℤ) : Cochain k where
  X n := Fiber k g (n-1)
  d _ := 0
  dd _ _ := rfl

section
variable {g : A → ℤ} {D : Cochain k}
  (r : ∀ n, (zeroCode k g).X n →ₗ[k] cycles D n)

def fromCycles : Chain (zeroCode k g) D where
  app n := (cycles D n).subtype.comp (r n)
  comm n x := by
    change D.d n (r n x).val = (r (n+1) 0).val
    rw [map_zero]
    exact (r n x).property

theorem fromCycles_quasi (h : ∀ n, Function.Bijective ((cls D n).comp (r n))) :
    Quasi (fromCycles r) := by
  constructor
  · intro n y hy
    let c : cycles D (n+1) := ⟨y,hy⟩
    obtain ⟨x,hx⟩ := (h (n+1)).surjective (cls D _ c)
    obtain ⟨z,hz⟩ := (boundary_at (D:=D) (n:=n) _).mp ((cls_eq _ _).mp hx)
    exact ⟨x,rfl,-z,by
      change (r (n+1) x).val + D.d n (-z) = y
      rw [map_neg,hz]
      change (r (n+1) x).val + -((r (n+1) x).val - y) = y
      abel⟩
  · rintro n x _ ⟨z,hz⟩
    have t : (cls D (n+1)).comp (r (n+1)) x = (cls D (n+1)).comp (r (n+1)) 0 := by
      rw [LinearMap.comp_apply,LinearMap.comp_apply,map_zero]
      apply (cls_eq _ _).mpr
      change (r (n+1) x).val - 0 ∈ boundaries D (n+1)
      rw [sub_zero]
      exact (boundary_at (D:=D) (n:=n) _).mpr ⟨z,hz⟩
    have e := (h (n+1)).injective t
    exact ⟨0,e.symm⟩

#print axioms fromCycles_quasi
end

section
open FormalDiagonalHessian DiagonalMixed Characteristic.K.HExt
variable {I : Type} [Fintype I] [DecidableEq I] {J : ℤ → Type}
  [∀ n, Fintype (J n)] (S : SideData k I false J)
  {m : Ops k (Sigma J)} (V : S.FullValid m) (hm : ContactDescent.Small.Minimal (susp J) m)

def fullArrow : KoszulModel.Arrow S.b false (susp J) m :=
  Bridge.toArrow V.morphism hm ((V.morphism.quasi_iff hm V.clean).mpr ⟨S.inv,V.inverse⟩)

def fullFirst : Chain (zeroCode k (susp J)) (HExt.model S.b false).c :=
  fromCycles (fullArrow S V hm).cycle

theorem fullFirst_quasi : Quasi (fullFirst S V hm) := by
  apply fromCycles_quasi
  intro n
  exact (fullArrow S V hm).onH n |>.bijective

#print axioms fullFirst_quasi
end
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
