import HigherReconstruction.GKErase
import HigherReconstruction.GKFactor

/-!
# The finite D₅ presentation follows by deleting the extending vertex
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u
variable {R : Type u} [CommRing R] {S : Type u} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}
  {B : Type u} [Ring B] [Algebra R B] {D : Diagram b B}



open BalancedModel
namespace Extending

variable {Λ : Type u} [Ring Λ] [Algebra R Λ] {q : Λ →ₐ[R] B}
    {H : Extended b Λ} (h : QuotientBy q (H.E none))

/-- No PBW assumption or finite-dimensional hypothesis; in
particular the parameter ring may be the full Cartan algebra. -/
theorem deleted (univ : Universal H) : Presented (erase h) where
  one := erased_one h
  property := by
    intro T inst alg D one
    obtain ⟨f,⟨e,x,_,_⟩,uniq⟩ := univ (pad D one)
    have kill : f (H.E none) = 0 := e none
    obtain ⟨g,hg⟩ := factor h f kill
    refine ⟨g,⟨fun i => (hg _).trans (e (some i)),fun a => (hg _).trans (x a)⟩,?_⟩
    rintro z ⟨vz,az⟩
    have ext : z.comp q = f := by
      refine uniq _ ⟨?_,az,?_,?_⟩
      · rintro (_|i)
        · exact (congrArg z h.kills).trans (map_zero z)
        · exact vz i
      · exact (congrArg z (removed h).1).trans (map_zero z)
      · exact (congrArg z (removed h).2).trans (map_zero z)
    apply AlgHom.ext
    intro b
    obtain ⟨l,rfl⟩ := h.onto b
    exact (DFunLike.congr_fun ext l).trans (hg l).symm

#print axioms deleted

end Extending

end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

