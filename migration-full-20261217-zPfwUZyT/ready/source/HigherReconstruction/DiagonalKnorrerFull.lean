import HigherReconstruction.DiagonalBRTVAdmitShift
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace Table
variable {L M : Table.{u,v,w} k S} {X Y Z T : S}
open ConeTransport

/-- A strict dg map on a given family, without assuming anything
about fully faithfulness. Target may be the table indexed by the
actual images; labels need not be distinct. -/
structure StrictMap (L M : Table.{u,v,w} k S) where
  f : ∀ X Y, Chain (L.hom X Y) (M.hom X Y)
  one : ∀ X, (f X X).app 0 (L.id X) = M.id X
  mul : ∀ {X Y Z : S} {p q n : ℤ} (e : p+q=n)
    (x : (L.hom Y Z).X p) (y : (L.hom X Y).X q),
    (f X Z).app n (L.m e x y) = M.m e ((f Y Z).app p x) ((f X Y).app q y)

namespace StrictMap
variable (F : L.StrictMap M)

theorem composition (e : i+j=n) (x : L.Hom Y Z i) (y : L.Hom X Y j) :
    onH (F.f X Z) n (L.comp e x y) =
      M.comp e (onH (F.f Y Z) i x) (onH (F.f X Y) j y) := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  rw [comp_cls,onH_cls,onH_cls,onH_cls,comp_cls]
  exact congrArg (cls (M.hom X Z) _) (Subtype.ext (F.mul e x.val y.val))

theorem identity (X : S) : onH (F.f X X) 0 (L.ident X) = M.ident X :=
  congrArg (cls (M.hom X X) 0) (Subtype.ext (F.one X))

theorem undo {a : L.Hom Z Y n} {b : L.Hom Y Z (-n)}
    (e : L.comp (add_neg_cancel n) a b = L.ident Y) (x : L.Hom X Y n) :
    L.comp (add_zero n) a (L.comp (neg_add_cancel n) b x) = x := by
  rw [← L.reassocH (add_neg_cancel n) (zero_add n),e,(unitH x).1]

/-- Fully faithful on H⁰ suffices: for every pair, only a *graded
retract* of a shift is used. No commuting shift isomorphism or
period-linearity of a dg equivalence is input. -/
def FullyFaithful : Prop := ∀ X Y, Function.Bijective (onH (F.f X Y) 0)

theorem bij (h : F.FullyFaithful) {a : L.Hom Z Y n} {b : L.Hom Y Z (-n)}
    (e : L.comp (add_neg_cancel n) a b = L.ident Y) (X : S) :
    Function.Bijective (onH (F.f X Y) n) := by
  have t : M.comp (add_neg_cancel n) (onH (F.f Z Y) n a)
      (onH (F.f Y Z) (-n) b) = M.ident Y := by rw [← F.composition,e,F.identity]
  constructor
  · intro s r eq
    have d : L.comp (neg_add_cancel n) b s = L.comp (neg_add_cancel n) b r := by
      apply (h X Z).injective
      rw [F.composition,F.composition,eq]
    exact (undo e s).symm.trans ((congrArg _ d).trans (undo e r))
  · intro x
    obtain ⟨c,hc⟩ := (h X Z).surjective (M.comp (neg_add_cancel n) (onH (F.f Y Z) (-n) b) x)
    exact ⟨L.comp (add_zero n) a c,by rw [F.composition,hc,undo t]⟩

def promote (h : F.FullyFaithful) (s : L.Shifts) : L.Arrow M where
  f := F.f
  one := F.one
  mul := F.mul
  quasi X Y := quasi_of_bij _ (fun n => by
    obtain ⟨Z,_,_,_,e⟩ := s Y n
    exact F.bij h e X)

#print axioms bij
#print axioms promote
end StrictMap

end Table
end HigherReconstruction.PointRecovery.Morita
end
