import D5ActualAffineCBHPathCartanUniversal
import Mathlib.Algebra.Algebra.Tower

/-! Restrict an exact signed Extended diagram through its actual
coefficient map, without changing any vertex or arrow mark. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation

universe u
variable {R S A : Type u} [CommRing R] [CommRing S] [Ring A]
variable [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
variable (b : Weyl.Vec R) (D : Extended (fun j => algebraMap R S (b j)) A)

private theorem restrict_smul (r : R) (a : A) :
    algebraMap R S r • a = r • a :=
  IsScalarTower.algebraMap_smul S r a

def extendedRestrictScalars : Extended b A where
  E := D.E
  X := D.X
  U := D.U
  Z := D.Z
  ortho := D.ortho
  source := D.source
  target := D.target
  sourceU := D.sourceU
  targetU := D.targetU
  sourceZ := D.sourceZ
  targetZ := D.targetZ
  extra := by simpa only [← map_add, ← map_neg, restrict_smul] using D.extra
  first := by simpa only [← map_sub, restrict_smul] using D.first
  second := by simpa only [← map_sub, restrict_smul] using D.second
  fork := by simpa only [← map_sub, restrict_smul] using D.fork
  pos := by simpa only [← map_sub, ← map_neg, restrict_smul] using D.pos
  neg := by simpa only [← map_add, ← map_neg, restrict_smul] using D.neg
  one := D.one

theorem extendedRestrictScalars_marks :
    (extendedRestrictScalars b D).E = D.E ∧ (extendedRestrictScalars b D).X = D.X ∧
      (extendedRestrictScalars b D).U = D.U ∧ (extendedRestrictScalars b D).Z = D.Z :=
  ⟨rfl, rfl, rfl, rfl⟩

#print axioms extendedRestrictScalars
#print axioms extendedRestrictScalars_marks
end AffinePresentation
