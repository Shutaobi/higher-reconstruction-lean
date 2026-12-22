import HigherReconstruction.DiagonalOrthogonalMany
import HigherReconstruction.DiagonalOrthogonalRotation

/-! # Cofibrant-type presentation for the explicit finite generation rules -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}

theorem Presented.many {I : Type} [Fintype I] (B : I → ModuleR Q)
    (h : ∀ i, Presented Y (B i)) :
    Presented Y (DiagonalRight.many B) := by
  choose P hP p hp using h
  let f : Natural (DiagonalRight.many P) (DiagonalRight.many B) := {
    atObj X := {
      app n := LinearMap.pi fun i => (((p i).atObj X).app n).comp (LinearMap.proj i)
      comm n x := funext fun i => ((p i).atObj X).comm n (x i) }
    natural _ _ _ e g x := funext fun i => (p i).natural _ _ _ e g (x i) }
  refine ⟨DiagonalRight.many P,Orthogonal.many P hP,f,?_⟩
  intro X
  constructor
  · intro n y hy
    choose x hx w hw using fun i => (hp i X).lift n (y i) (congrFun hy i)
    exact ⟨x,funext hx,w,funext hw⟩
  · rintro n x hx ⟨w,hw⟩
    choose a ha using fun i => (hp i X).detect n (x i) (congrFun hx i) ⟨w i,congrFun hw i⟩
    exact ⟨a,funext ha⟩

theorem Presented.generated {B D : ModuleR Q} (hB : Presented Y B) (g : Generated B D) :
    Presented Y D := by
  induction g with
  | base => exact hB
  | forward f hf _ ih => exact ih.forward f hf
  | back f hf _ ih => exact ih.back f hf
  | shift _ ih => exact ih.shift
  | unshift _ ih => exact ih.unshift
  | sum _ ih => exact Presented.many _ ih
  | cone f _ _ ih ik => exact ih.cone ik f
  | extension f _ _ ih ik => exact Presented.extension f ih ik

#print axioms Presented.many
#print axioms Presented.generated
end
end HigherReconstruction.DiagonalEnriched
