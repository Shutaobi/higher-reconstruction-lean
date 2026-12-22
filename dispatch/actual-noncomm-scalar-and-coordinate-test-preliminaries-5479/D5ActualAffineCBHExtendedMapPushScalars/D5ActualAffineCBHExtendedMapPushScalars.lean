import D5ActualAffineCBHExtendedRestrictScalars

/-! Functoriality of the literal signed Extended diagram, both for
a map of the represented algebra and for extending its scalars. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation

universe u
section Map
variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
variable {b : Weyl.Vec R} (D : Extended b A) (f : A →ₐ[R] B)

def extendedMapAlgebra : Extended b B where
  E i := f (D.E i)
  X a := f (D.X a)
  U := f D.U
  Z := f D.Z
  ortho i j := by
    by_cases h : i = j
    · simpa only [map_mul, if_pos h] using congrArg f (D.ortho i j)
    · simpa only [map_mul, if_neg h, map_zero] using congrArg f (D.ortho i j)
  source a := by simpa only [map_mul] using congrArg f (D.source a)
  target a := by simpa only [map_mul] using congrArg f (D.target a)
  sourceU := by simpa only [map_mul] using congrArg f D.sourceU
  targetU := by simpa only [map_mul] using congrArg f D.targetU
  sourceZ := by simpa only [map_mul] using congrArg f D.sourceZ
  targetZ := by simpa only [map_mul] using congrArg f D.targetZ
  extra := by simpa only [map_mul, map_smul] using congrArg f D.extra
  first := by simpa only [map_mul, map_smul] using congrArg f D.first
  second := by simpa only [map_mul, map_sub, map_smul] using congrArg f D.second
  fork := by simpa only [map_mul, map_add, map_sub, map_smul] using congrArg f D.fork
  pos := by simpa only [map_mul, map_smul] using congrArg f D.pos
  neg := by simpa only [map_mul, map_smul] using congrArg f D.neg
  one := by simpa only [map_add, map_one] using congrArg f D.one
end Map

section Scalar
variable {R S A : Type u} [CommRing R] [CommRing S] [Ring A]
variable [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
variable {b : Weyl.Vec R} (D : Extended b A)

private theorem pushed_smul (r : R) (x : A) :
    algebraMap R S r • x = r • x :=
  IsScalarTower.algebraMap_smul S r x

def extendedPushScalars : Extended (fun j => algebraMap R S (b j)) A where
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
  extra := by simpa only [← map_add, ← map_neg, pushed_smul] using D.extra
  first := by simpa only [← map_sub, pushed_smul] using D.first
  second := by simpa only [← map_sub, pushed_smul] using D.second
  fork := by simpa only [← map_sub, pushed_smul] using D.fork
  pos := by simpa only [← map_sub, ← map_neg, pushed_smul] using D.pos
  neg := by simpa only [← map_add, ← map_neg, pushed_smul] using D.neg
  one := D.one
end Scalar

section Parameter
variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
variable {b c : Weyl.Vec R}

def extendedChangeParameter (h : b = c) (D : Extended b A) : Extended c A := h ▸ D

theorem extendedChangeParameter_marks (h : b = c) (D : Extended b A) :
    (extendedChangeParameter h D).E = D.E ∧ (extendedChangeParameter h D).X = D.X ∧
      (extendedChangeParameter h D).U = D.U ∧ (extendedChangeParameter h D).Z = D.Z := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩
end Parameter

#print axioms extendedMapAlgebra
#print axioms extendedPushScalars
#print axioms extendedChangeParameter_marks
end AffinePresentation
