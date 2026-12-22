import HigherReconstruction.D5GeoFoldActions

/-!
§5.2. The two IW input statements and local duality only; the source V,
its actions, its base module and the parameter quotient are fixed before
asking for the external comparison. There is no field relating dg odd
cohomology to stable Hom in this interface.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
open ResidueDual Matlis
universe u
variable {k R A M V : Type u} [Field k] [Ring R] [Algebra (O k) R]
    [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
    [Algebra k R] [IsScalarTower k (O k) R]
    [AddCommGroup V] [Module k V]
    (F : Parameter k A R) (C : Chart k R) [Module C.T V] [IsScalarTower k C.T V]
    (stable : FixedPhi.Actions k k A V)

structure IW where
  iw43 : ∀ n (x : V), x ∈ layer (IsLocalRing.maximalIdeal C.T) V n → x = 0
  D : Type u
  [addD : AddCommGroup D]
  [vecD : Module k D]
  ext : FixedPhi.Actions k k R D
  iw : V →ₗ[k] D
  iw_onto : Function.Surjective iw
  iw_ker : ∀ x, iw x = 0 → ∃ n, x ∈ layer (IsLocalRing.maximalIdeal C.T) V n
  iw_left : ∀ a x, iw (stable.left a x) = ext.left (F.q a) (iw x)
  iw_right : ∀ x a, iw (stable.right x a) = ext.right (iw x) (F.q a)
  E : Type u
  [addE : AddCommGroup E]
  [vecE : Module k E]
  [baseE : Module C.T E]
  [towerE : IsScalarTower k C.T E]
  [injectiveE : Module.Injective C.T E]
  seed : Seed k (IsLocalRing.maximalIdeal C.T) E
  ld : D ≃ₗ[k] (C.H →ₗ[C.T] E)
  ld_left : ∀ a x, ld (ext.left a x) = (ld x).comp (C.rhs a)
  ld_right : ∀ x a, ld (ext.right x a) = (ld x).comp (C.lhs a)

attribute [instance] IW.addD IW.vecD IW.addE IW.vecE IW.baseE IW.towerE IW.injectiveE

namespace IW
variable {F C stable} (I : IW F C stable)
    (b : FixedPhi.Actions k k A M) (e : M ≃ₗ[k] V)
    (l : ∀ a x, e (b.left a x)=stable.left a (e x))
    (r : ∀ x a, e (b.right x a)=stable.right (e x) a)

def duality : Chart.Duality F C b where
  V := V
  stable := stable
  booth := e
  booth_left := l
  booth_right := r
  iw43 := I.iw43
  D := I.D
  ext := I.ext
  iw := I.iw
  iw_onto := I.iw_onto
  iw_ker := I.iw_ker
  iw_left := I.iw_left
  iw_right := I.iw_right
  E := I.E
  seed := I.seed
  ld := I.ld
  ld_left := I.ld_left
  ld_right := I.ld_right

theorem comparison (x : M) : (I.duality b e l r).booth x=e x := rfl

end IW

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
