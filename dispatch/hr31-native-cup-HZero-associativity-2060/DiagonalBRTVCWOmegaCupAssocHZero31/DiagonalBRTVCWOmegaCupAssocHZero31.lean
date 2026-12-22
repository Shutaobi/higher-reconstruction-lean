import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocFull31
import HigherReconstruction.DiagonalBRTVCWOmegaCupActualHZero31

/-! Associativity on the actual H⁰ quotient of the full singular Hom
complex. All three representatives already descend independently. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularHom (cochain)
open DiagonalClasses (H cls exacts)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C D : BoundedCoh R}

theorem boundedCupHZero_assoc31 (a : H (cochain k A B) 0)
    (b : H (cochain k B C) 0) (c : H (cochain k C D) 0) :
    boundedCupHZero31 k (boundedCupHZero31 k a b) c =
      boundedCupHZero31 k a (boundedCupHZero31 k b c) := by
  obtain ⟨a₀,rfl⟩ := (exacts (cochain k A B) 0).mkQ_surjective a
  obtain ⟨b₀,rfl⟩ := (exacts (cochain k B C) 0).mkQ_surjective b
  obtain ⟨c₀,rfl⟩ := (exacts (cochain k C D) 0).mkQ_surjective c
  rw [boundedCupHZero_cls31,boundedCupHZero_cls31,boundedCupHZero_cls31,boundedCupHZero_cls31]
  apply congrArg (cls (cochain k A D) 0)
  apply Subtype.ext
  exact boundedCupFull_assoc31 k 0 0 0 a₀.val b₀.val c₀.val

#print axioms boundedCupHZero_assoc31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
