import HigherReconstruction.HR67SameFFiniteStructureCechSheafProductDifferential
import HigherReconstruction.HR67SameFFiniteStructureCechSheafTripleFaceIdentity
import HigherReconstruction.D5GeoCechSquare

/-! Cancel the two-step terms in the original signed triple row in
the category of sheaves of modules. The sign reversal is the old
flip_weight; equality of the two morphisms uses the actual double-face
identity and the original equality of product projections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable (X : Scheme.{u}) [CompactSpace X]
  (Q : Intersection (nativeSameFFiniteAffineSize X) 2)

def nativeSameFFiniteStructureCechSheafDoubleTerm (p : Pairs Q.val) :
    nativeSameFFiniteStructureCechSheafCochains X 0 ⟶
      nativeSameFFiniteStructureCechSheafTripleTerm X Q :=
  nativeSameFFiniteStructureCechSheafProj X 0 (face (face Q p.1) p.2) ≫
    (nativeSameFFiniteStructureCechSheafFace X (face Q p.1) p.2 ≫
      nativeSameFFiniteStructureCechSheafTripleFace X Q p.1)

theorem nativeSameFFiniteStructureCechSheafDoubleTerm_flip (p : Pairs Q.val) :
    nativeSameFFiniteStructureCechSheafDoubleTerm X Q (flip Q.val p) =
      nativeSameFFiniteStructureCechSheafDoubleTerm X Q p := by
  let a := p.1
  let b := (flip Q.val p).1
  have hn : a.val ≠ b.val := (Finset.mem_erase.mp p.2.property).1.symm
  let i := nativeCechTripleRetainedFace Q a b hn
  let j := nativeCechTripleRetainedFace Q b a hn.symm
  let s := face (face Q a) i
  let t := face (face Q b) j
  let f := nativeSameFFiniteStructureCechSheafFace X (face Q a) i ≫
    nativeSameFFiniteStructureCechSheafTripleFace X Q a
  let g := nativeSameFFiniteStructureCechSheafFace X (face Q b) j ≫
    nativeSameFFiniteStructureCechSheafTripleFace X Q b
  have e : s = t := nativeCechTripleDoubleFace_eq Q a b hn
  let w := eqToHom (congrArg (nativeSameFFiniteStructureCechSheafFamily X 0) e)
  have hf : f = w ≫ g := nativeSameFFiniteStructureCechSheafTripleFace_exchange X Q a b hn
  have hp : nativeSameFFiniteStructureCechSheafProj X 0 s ≫ w =
      nativeSameFFiniteStructureCechSheafProj X 0 t :=
    nativeSameFFiniteStructureCechSheafProj_change X 0 e
  change nativeSameFFiniteStructureCechSheafProj X 0 t ≫ g =
    nativeSameFFiniteStructureCechSheafProj X 0 s ≫ f
  calc
    _ = (nativeSameFFiniteStructureCechSheafProj X 0 s ≫ w) ≫ g :=
      congrArg (fun k => k ≫ g) hp.symm
    _ = nativeSameFFiniteStructureCechSheafProj X 0 s ≫ (w ≫ g) :=
      Category.assoc _ _ _
    _ = _ := congrArg (fun k => nativeSameFFiniteStructureCechSheafProj X 0 s ≫ k) hf.symm

def nativeSameFFiniteStructureCechSheafDoubleSummand (p : Pairs Q.val) :
    nativeSameFFiniteStructureCechSheafCochains X 0 ⟶
      nativeSameFFiniteStructureCechSheafTripleTerm X Q :=
  weight Q.val p • nativeSameFFiniteStructureCechSheafDoubleTerm X Q p

theorem nativeSameFFiniteStructureCechSheafDoubleSummand_flip (p : Pairs Q.val) :
    nativeSameFFiniteStructureCechSheafDoubleSummand X Q (flip Q.val p) =
      -nativeSameFFiniteStructureCechSheafDoubleSummand X Q p := by
  unfold nativeSameFFiniteStructureCechSheafDoubleSummand
  rw [flip_weight, nativeSameFFiniteStructureCechSheafDoubleTerm_flip, neg_zsmul]

theorem nativeSameFFiniteStructureCechSheafDoubleSum_zero :
    (∑ p : Pairs Q.val, nativeSameFFiniteStructureCechSheafDoubleSummand X Q p) = 0 := by
  classical
  exact Finset.sum_involution (fun p _ => flip Q.val p)
    (fun p _ => by rw [nativeSameFFiniteStructureCechSheafDoubleSummand_flip, add_neg_cancel])
    (fun p _ _ => by
      intro e
      exact (Finset.mem_erase.mp p.2.property).1
        (congrArg (fun z : Pairs Q.val => z.1.val) e))
    (fun p _ => Finset.mem_univ _) (fun p _ => (flipEquiv Q.val).left_inv p)

#print axioms nativeSameFFiniteStructureCechSheafDoubleTerm_flip
#print axioms nativeSameFFiniteStructureCechSheafDoubleSum_zero
end HigherReconstruction.D5ActualAffine
end
