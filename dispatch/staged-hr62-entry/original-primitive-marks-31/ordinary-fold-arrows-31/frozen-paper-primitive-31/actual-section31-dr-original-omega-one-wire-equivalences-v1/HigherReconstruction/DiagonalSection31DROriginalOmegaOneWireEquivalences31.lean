import HigherReconstruction.DiagonalSection31DROriginalOmegaOneDualGrades31

/-! On the same actual one-simplex, the degree-zero and degree-one
submodules are the two literal polynomial wires used by Vectors.Omega
and Hochschild.Omega. No dimensions or polynomial cutoffs are added. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
variable {k : Type} [Field k] [CharZero k]

def evenWire31 (k : Type) [Field k] [CharZero k] : Polynomial k ≃ₗ[k] piece k 1 0 :=
  LinearEquiv.ofBijective (polyPiece31 k) (by
    constructor
    · intro p q h
      exact poly_injective31 k (congrArg Subtype.val h)
    · intro f
      refine ⟨(dualRead31 k f.val).fst, Subtype.ext ?_⟩
      change poly31 k (dualRead31 k f.val).fst = f.val
      have h := dualWrite_read31 f.val
      unfold dualWrite31 at h
      rw [dualRead_even_snd_zero31 f, map_zero, add_zero] at h
      exact h)

def oddWire31 (k : Type) [Field k] [CharZero k] : Polynomial k ≃ₗ[k] piece k 1 1 :=
  LinearEquiv.ofBijective (dpolyPiece31 k) (by
    constructor
    · intro p q h
      exact dpoly_injective31 k (congrArg Subtype.val h)
    · intro f
      refine ⟨(dualRead31 k f.val).snd, Subtype.ext ?_⟩
      change dpoly31 k (dualRead31 k f.val).snd = f.val
      have h := dualWrite_read31 f.val
      unfold dualWrite31 at h
      rw [dualRead_odd_fst_zero31 f, map_zero, zero_add] at h
      exact h)

theorem evenWire_read31 (p : Polynomial k) :
    evenWire31 k p = polyPiece31 k p := rfl

theorem oddWire_read31 (p : Polynomial k) :
    oddWire31 k p = dpolyPiece31 k p := rfl

#print axioms evenWire31
#print axioms oddWire31
#print axioms evenWire_read31
#print axioms oddWire_read31
end HigherReconstruction.HRForms.Line
end
