import HigherReconstruction.HR67SameFFiniteCechStructureSlotComposition

/-! The native double-face identity at one actual three-element slot.
Deleting the two distinct marked indices in either order ends at
the same singleton. The only transport is its literal equality; all
other arrows are the original structure-sheaf restriction morphisms. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {m : ℕ} (q : Intersection m 2) (i j : Face q.val) (h : i.val ≠ j.val)

def nativeCechTripleRetainedFace : Face (face q i).val :=
  ⟨j.val, Finset.mem_erase.mpr ⟨h.symm, j.property⟩⟩

theorem nativeCechTripleDoubleFace_eq :
    face (face q i) (nativeCechTripleRetainedFace q i j h) =
      face (face q j) (nativeCechTripleRetainedFace q j i h.symm) := by
  apply Subtype.ext
  change (q.val.erase i.val).erase j.val = (q.val.erase j.val).erase i.val
  ext k
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨hj, hi, hk⟩
    exact ⟨hi, hj, hk⟩
  · rintro ⟨hi, hj, hk⟩
    exact ⟨hj, hi, hk⟩

variable (X : Scheme.{u}) [CompactSpace X]
  (Q : Intersection (nativeSameFFiniteAffineSize X) 2)

abbrev nativeSameFFiniteStructureCechSheafTripleTerm : X.Modules :=
  nativeSameFFiniteCechStructureSlot X Q.val

def nativeSameFFiniteStructureCechSheafTripleFace (a : Face Q.val) :
    nativeSameFFiniteStructureCechSheafPairTerm X (face Q a) ⟶
      nativeSameFFiniteStructureCechSheafTripleTerm X Q :=
  nativeSameFFiniteCechStructureSlotRestriction X (Finset.erase_subset a.val Q.val)

theorem nativeSameFFiniteStructureCechSheafTripleFace_exchange
    (a b : Face Q.val) (hab : a.val ≠ b.val) :
    let i := nativeCechTripleRetainedFace Q a b hab
    let j := nativeCechTripleRetainedFace Q b a hab.symm
    let e := nativeCechTripleDoubleFace_eq Q a b hab
    nativeSameFFiniteStructureCechSheafFace X (face Q a) i ≫
        nativeSameFFiniteStructureCechSheafTripleFace X Q a =
      eqToHom (congrArg (nativeSameFFiniteStructureCechSheafZeroTerm X) e) ≫
        (nativeSameFFiniteStructureCechSheafFace X (face Q b) j ≫
          nativeSameFFiniteStructureCechSheafTripleFace X Q b) := by
  let i := nativeCechTripleRetainedFace Q a b hab
  let j := nativeCechTripleRetainedFace Q b a hab.symm
  let A := face Q a
  let B := face Q b
  let S := face A i
  let T := face B j
  have e : S = T := nativeCechTripleDoubleFace_eq Q a b hab
  have es : S.val = T.val := congrArg Subtype.val e
  have p : S.val ⊆ A.val := Finset.erase_subset i.val A.val
  have r : A.val ⊆ Q.val := Finset.erase_subset a.val Q.val
  have p' : T.val ⊆ B.val := Finset.erase_subset j.val B.val
  have r' : B.val ⊆ Q.val := Finset.erase_subset b.val Q.val
  change nativeSameFFiniteCechStructureSlotRestriction X p ≫
      nativeSameFFiniteCechStructureSlotRestriction X r =
    eqToHom (congrArg (nativeSameFFiniteCechStructureSlot X) es) ≫
      (nativeSameFFiniteCechStructureSlotRestriction X p' ≫
        nativeSameFFiniteCechStructureSlotRestriction X r')
  calc
    _ = nativeSameFFiniteCechStructureSlotRestriction X (p.trans r) :=
      nativeSameFFiniteCechStructureSlotRestriction_comp X p r
    _ = eqToHom (congrArg (nativeSameFFiniteCechStructureSlot X) es) ≫
        nativeSameFFiniteCechStructureSlotRestriction X (p'.trans r') :=
      (nativeSameFFiniteCechStructureSlotRestriction_changeSource X es (p'.trans r')).symm
    _ = _ := by rw [nativeSameFFiniteCechStructureSlotRestriction_comp X p' r']

#print axioms nativeCechTripleDoubleFace_eq
#print axioms nativeSameFFiniteStructureCechSheafTripleFace_exchange
end HigherReconstruction.D5ActualAffine
end
