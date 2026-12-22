import HigherReconstruction.HHBCKHom
import HigherReconstruction.HHBCKShift

/-! The shift computation on actual maps is an isomorphism of k-spaces. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open CategoryTheory
universe u
variable {k A R Q : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] {M : Model k A R} {P : DGSide M Q}
  {V W X Y : Obj P}

section ActualDerived
open HHArityCone
variable {S T : Type u} [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {U : RightAct k R S} {Wt : RightAct k R T} (Y₀ : Resolution P U)
  (hY : iSupIndep Y₀.dg.weight)
local notation "BY" => (fun p => LinearMap.range (LinearSystem.boundary (linearResolved Y₀ Wt) p))
local notation "AUG" => asClass (augmentation Y₀ hY)
local notation "PY" => resolutionObj Y₀ hY
local notation "S0" => concentratedObj P U

def cohomToKLinear (p : ℤ) :
    (linearResolved Y₀ Wt).H p ≃ₗ[k] (PY ⟶ shiftObj P Wt (p+1)) :=
  LinearEquiv.ofBijective
    { toFun := cohomToK (W:=Wt) Y₀ hY p
      map_add' := by
        intro x y
        obtain ⟨f,rfl⟩ := (BY p).mkQ_surjective x
        obtain ⟨g,rfl⟩ := (BY p).mkQ_surjective y
        rw [← map_add]
        change asClass (cycleToClosed (W:=Wt) Y₀ hY p (f+g)) =
          asClass (cycleToClosed (W:=Wt) Y₀ hY p f) + asClass (cycleToClosed (W:=Wt) Y₀ hY p g)
        rw [asClass_add]
        exact congrArg asClass (Closed.ext rfl)
      map_smul' := by
        intro a x
        obtain ⟨f,rfl⟩ := (BY p).mkQ_surjective x
        rw [← map_smul]
        change asClass (cycleToClosed (W:=Wt) Y₀ hY p (a • f)) = a • asClass (cycleToClosed (W:=Wt) Y₀ hY p f)
        rw [asClass_smul]
        exact congrArg asClass (Closed.ext rfl) }
    (cohomToK_bijective (W:=Wt) Y₀ hY p)

#print axioms cohomToKLinear
end ActualDerived
end HigherReconstruction.HHBarMap.LiteralK
end
