import HigherReconstruction.HR67SameFFiniteCechEnumeratedFace
import HigherReconstruction.HR67SameFFiniteCechPermutationMinor

/-! On the actual erased supports, an increasing enumeration induces
the increasing face enumeration. Re-enumeration induces the exact
succAbove permutation minor, with the same face on both sides. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {n : ℕ}

theorem nativeSameFFiniteCechEnumeratedFace_permute
    (s : Intersection (nativeSameFFiniteAffineSize X) (n + 1))
    (t : Fin (n + 2) ≃ ↥s.val) (p : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2)) :
    nativeSameFFiniteCechEnumeratedFace (X := X) s (p.trans t) j =
      (nativeCechPermutationMinor (n := n + 1) p j).trans
        (nativeSameFFiniteCechEnumeratedFace (X := X) s t (p j)) := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  change ((nativeSameFFiniteCechEnumeratedFace (X := X) s (p.trans t) j) i).val =
    ((nativeSameFFiniteCechEnumeratedFace (X := X) s t (p j))
      (nativeCechPermutationMinor (n := n + 1) p j i)).val
  simp only [nativeSameFFiniteCechEnumeratedFace_apply, nativeCechPermutationMinor_succAbove,
    Equiv.trans_apply]
  exact nativeSameFFiniteCechEnumeratedFace_apply (X := X) s (p.trans t) j i

theorem nativeSameFFiniteCechEnumeratedFace_ordered
    (s : Intersection (nativeSameFFiniteAffineSize X) (n + 1)) (j : Fin (n + 2)) :
    let t := (s.val.orderIsoOfFin s.property).toEquiv
    let d := face s (t j)
    nativeSameFFiniteCechEnumeratedFace (X := X) s t j =
      (d.val.orderIsoOfFin d.property).toEquiv := by
  let t := (s.val.orderIsoOfFin s.property).toEquiv
  let d := face s (t j)
  let F := nativeSameFFiniteCechEnumeratedFace (X := X) s t j
  let g : Fin (n + 1) → Fin (nativeSameFFiniteAffineSize X) := fun i => (F i).val
  have h : StrictMono g := by
    intro i k hik
    change (F i).val < (F k).val
    simp only [F, nativeSameFFiniteCechEnumeratedFace_apply]
    exact (s.val.orderEmbOfFin s.property).strictMono ((Fin.strictMono_succAbove j) hik)
  have h' : g = d.val.orderEmbOfFin d.property :=
    Finset.orderEmbOfFin_unique d.property (fun i => (F i).property) h
  change F = (d.val.orderIsoOfFin d.property).toEquiv
  apply Equiv.ext
  intro i
  apply Subtype.ext
  exact congrFun h' i

#print axioms nativeSameFFiniteCechEnumeratedFace_permute
#print axioms nativeSameFFiniteCechEnumeratedFace_ordered
end HigherReconstruction.D5ActualAffine
end
