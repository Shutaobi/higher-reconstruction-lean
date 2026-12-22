import HigherReconstruction.DiagonalMoritaModel
import HigherReconstruction.DiagonalMoritaTransport
import HigherReconstruction.DiagonalKSSpan
import HigherReconstruction.HHBarCharUpperRetract
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} (φ : k →+* A)
open DiagonalTensor (forget)

theorem split (r : Retract U V) : (pair φ U V).Split false true := by
  let L := pair φ U V
  let x : L.ZMap false true 0 := ⟨r.inn,r.di⟩
  let y : L.ZMap true false 0 := ⟨r.out,r.do'⟩
  refine ⟨cls (L.hom false true) 0 x,cls (L.hom true false) 0 y,?_⟩
  rw [Table.comp_cls]
  exact congrArg (cls (L.hom false false) 0) (Subtype.ext r.back)

theorem through (h : (pair φ U V).Split false true) : Nonempty (KS.Through U V Unit) := by
  obtain ⟨x,y,h⟩ := h
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  rw [Table.comp_cls,Table.ident,cls_eq] at h
  let f : KS.ZMap U V 0 := ⟨x.val,x.property⟩
  let g : KS.ZMap V U 0 := ⟨y.val,y.property⟩
  refine ⟨KS.Through.single (cls (H U V) 0 f) (cls (H V U) 0 g) ?_⟩
  rw [KS.comp_cls,KS.ident,cls_eq]
  exact (boundary_iff φ (D:=H U U) (n:=0) _).mpr h

variable {B : Type v} [CommRing B] {q : Periodic B} {Y Z : Probe B q} (ψ : k →+* B)

theorem pass {φ : k →+* A} {ψ : k →+* B} (r : Retract U V)
    (F : Table.Path (pair φ U V) (pair ψ Y Z)) :
    Zigzag (Endk φ U) (Endk ψ Y) ∧ Nonempty (KS.Through Y Z Unit) :=
  ⟨F.ends false,through ψ ((F.split false true).mp (split φ r))⟩

#print axioms split
#print axioms through
#print axioms pass
end HigherReconstruction.PointRecovery.Morita
end
