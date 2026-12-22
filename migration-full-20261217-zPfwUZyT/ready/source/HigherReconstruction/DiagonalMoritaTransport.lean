import HigherReconstruction.DiagonalMoritaCompose
import HigherReconstruction.DiagonalMoritaPath
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

namespace Table
variable {L M : Table.{u,v,w} k S} {U V W : S} (F : L.Arrow M)

theorem Arrow.composition (e : i+j=n) (x : L.Hom V W i) (y : L.Hom U V j) :
    onH (F.f U W) n (L.comp e x y) =
      M.comp e (onH (F.f V W) i x) (onH (F.f U V) j y) := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  rw [comp_cls,onH_cls,onH_cls,onH_cls,comp_cls]
  exact congrArg (cls (M.hom U W) _) (Subtype.ext (F.mul e x.val y.val))

theorem Arrow.identity (U : S) :
    onH (F.f U U) 0 (L.ident U) = M.ident U :=
  congrArg (cls (M.hom U U) 0) (Subtype.ext (F.one U))

include F in
theorem Arrow.split (U V : S) : L.Split U V ↔ M.Split U V := by
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_,_,(F.composition (zero_add _) y x).symm.trans
      ((congrArg _ h).trans (F.identity U))⟩
  · rintro ⟨x,y,h⟩
    obtain ⟨x,rfl⟩ := (onH_bij _ (F.quasi U V) 0).surjective x
    obtain ⟨y,rfl⟩ := (onH_bij _ (F.quasi V U) 0).surjective y
    refine ⟨x,y,(onH_bij _ (F.quasi U U) 0).injective ?_⟩
    rwa [F.composition,F.identity]

/-- The restriction of an enhanced equivalence to the named objects
and their images, allowing arbitrarily oriented replacement arrows. -/
inductive Path : Table.{u,v,w} k S → Table.{u,v,w} k S → Prop
  | right {L M} (F : Arrow L M) : Path L M
  | symm {L M} (h : Path L M) : Path M L
  | trans {L M N} (h : Path L M) (h' : Path M N) : Path L N

namespace Path

theorem split (h : L.Path M) (U V : S) : L.Split U V ↔ M.Split U V := by
  induction h with
  | right F => exact F.split _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem ends (h : L.Path M) (a : S) : Zigzag (L.atLabel a) (M.atLabel a) := by
  induction h with
  | right F => exact Zigzag.right (F.algebra a) (F.checked a)
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

#print axioms Arrow.composition
#print axioms split
#print axioms ends
end Path
end Table
end HigherReconstruction.PointRecovery.Morita
end
