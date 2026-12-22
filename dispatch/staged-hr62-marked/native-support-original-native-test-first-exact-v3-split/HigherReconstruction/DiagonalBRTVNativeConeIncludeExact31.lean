import HigherReconstruction.DiagonalBRTVNativeConeIncludeData31
import HigherReconstruction.DiagonalBRTVNativeConeIncludeRepresentatives31
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalTriangle DiagonalTower
open DiagonalClasses (cycles cls cls_eq exacts onH onH_cls)
universe u v
variable {k : Type u} [Field k] {D E : Cochain.{u,v} k} (f : Chain D E)

theorem actualNativeConeInclude_H_exact_succ31 (n : ℤ) (y : DiagonalClasses.H E (n+1)) :
    onH (actualNativeConeInclude31 f) (n+1) y = 0 ↔ ∃ x, onH f (n+1) x = y := by
  obtain ⟨b,rfl⟩ := (exacts E (n+1)).mkQ_surjective y
  change onH (actualNativeConeInclude31 f) (n+1) (cls E (n+1) b) = 0 ↔
    ∃ x, onH f (n+1) x = cls E (n+1) b
  rw [actualNativeConeInclude_clsZero31]
  constructor
  · intro h
    obtain ⟨a,ha⟩ := actualNativeConeInclude_boundaryDetect31 f n b h
    refine ⟨cls D (n+1) a,(onH_cls f (n+1) a).trans ?_⟩
    exact (cls_eq (DiagonalClasses.onCycles f (n+1) a) b).mpr ha
  · rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := (exacts D (n+1)).mkQ_surjective x
    have h : cls E (n+1) (DiagonalClasses.onCycles f (n+1) a) = cls E (n+1) b :=
      (onH_cls f (n+1) a).symm.trans hx
    exact actualNativeConeInclude_boundaryLift31 f n a b ((cls_eq _ _).mp h)

theorem actualNativeConeInclude_H_exact31 (n : ℤ) (y : DiagonalClasses.H E n) :
    onH (actualNativeConeInclude31 f) n y = 0 ↔ ∃ x, onH f n x = y := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, m+1=n := ⟨n-1,by omega⟩
  exact actualNativeConeInclude_H_exact_succ31 f m y

#print axioms actualNativeConeInclude_H_exact_succ31
#print axioms actualNativeConeInclude_H_exact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
