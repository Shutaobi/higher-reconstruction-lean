import HigherReconstruction.GZLiteralAtoms
import HigherReconstruction.HR67GZOriginalDoubleJunctionProduct

/-! Signed degrees on the actual pre-deletion singleton paths and their
full coefficient atoms. The native reverse slot is not an assumption
about a second model's cyclic pairing. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg
open scoped Classical
universe u
variable {I J : Type u} (q : GradedQuiver I J)
local notation "Γq" => (PCDual.GZ.gamma q)

theorem originalNativeSingleton_signed_degrees (a : J) (i : I) :
    Literal.degree I (Letter I J) Γq (originalLengthOneWord Γq (original a)).val = 0 ∧
    Literal.degree I (Letter I J) Γq (originalLengthOneWord Γq (reverse a)).val = -1 ∧
    Literal.degree I (Letter I J) Γq (originalLengthOneWord Γq (time i)).val = -2 :=
  ⟨rfl, rfl, rfl⟩

variable {k : Type u} [Field k]

theorem originalNativeSingleton_atoms_homogeneous (a : J) (i : I) :
    Literal.homogeneous 0 (Literal.atom (k:=k) (q:=Γq) (q.src a) [original a]) ∧
    Literal.homogeneous (-1) (Literal.atom (k:=k) (q:=Γq) (q.dst a) [reverse a]) ∧
    Literal.homogeneous (-2) (Literal.atom (k:=k) (q:=Γq) i [time i]) :=
  ⟨Literal.atom_grade (k:=k) (q:=Γq) (q.src a) [original a],
    Literal.atom_grade (k:=k) (q:=Γq) (q.dst a) [reverse a],
    Literal.atom_grade (k:=k) (q:=Γq) i [time i]⟩

theorem originalNativeDirectReverse_mixed_coeff_zero (a b : J) :
    Literal.atom (k:=k) (q:=Γq) (q.src a) [original a]
        (originalLengthOneWord Γq (reverse b)).val = 0 ∧
    Literal.atom (k:=k) (q:=Γq) (q.dst b) [reverse b]
        (originalLengthOneWord Γq (original a)).val = 0 := by
  constructor
  · apply (originalNativeSingleton_atoms_homogeneous (k:=k) q a (q.src a)).1
    rw [(originalNativeSingleton_signed_degrees q b (q.src a)).2.1]
    decide
  · apply (originalNativeSingleton_atoms_homogeneous (k:=k) q b (q.src a)).2.1
    rw [(originalNativeSingleton_signed_degrees q a (q.src a)).1]
    decide

#print axioms originalNativeSingleton_signed_degrees
#print axioms originalNativeSingleton_atoms_homogeneous
#print axioms originalNativeDirectReverse_mixed_coeff_zero
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
