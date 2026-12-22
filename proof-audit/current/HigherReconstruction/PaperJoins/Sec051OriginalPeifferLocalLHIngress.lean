import HigherReconstruction.PeifferPresentation
import HigherReconstruction.LHMiddle

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress

open HHPrimitive
universe u

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

def originalPeifferLive51 : Anchor.Live k :=
  ⟨full W, ⟨⟨(fullH0 W).symm 0, (fullH0 W).symm 1,
    fun e => zero_ne_one ((fullH0 W).symm.injective e)⟩⟩⟩

def originalPeifferCoordinates51 : Anchor.Local.Coordinates (originalPeifferLive51 W) where
  I := (basis W).I
  b := (basis W).b
  deg i := (basis W).g i + 1
  u := (basis W).u₀
  un := (basis W).unit
  degree_unit := calc
    (basis W).g (basis W).u₀ + 1 = (-1 : ℤ) + 1 :=
      congrArg (fun n : ℤ => n + 1) (basis W).unitGrade
    _ = 0 := by decide
  wt := (basis W).grade
  coeff := fun _n _x hx i hi => (basis W).support hx i hi

theorem originalPeifferBasisRead51 :
    (originalPeifferCoordinates51 W).r = (basis W).ev := rfl

theorem originalPeifferWeight51 (i : (basis W).I) :
    (originalPeifferCoordinates51 W).w i = (basis W).g i := by
  change (basis W).g i + 1 - 1 = (basis W).g i
  omega

def originalPeifferLHFibre51 (lh : Anchor.Local.LHInput k) :
    Anchor.Local.Fibre (originalPeifferCoordinates51 W) := by
  let X := originalPeifferLive51 W
  let P : Anchor.Local.Coordinates X := originalPeifferCoordinates51 W
  exact Classical.choice (lh X P (Anchor.Local.unitClass X) P.raw_degree P.raw_zero
    P.uncurved P.raw_square P.raw_unit P.raw_split)

theorem originalPeifferUpRead51 (lh : Anchor.Local.LHInput k) :
    let F := originalPeifferLHFibre51 W lh
    (Anchor.Local.incl (originalPeifferCoordinates51 W).r).comp
        (Anchor.Local.lift F.up.s F.frame) = HHBarMap.unary F.up.f :=
  (originalPeifferLHFibre51 W lh).up.lift_read

#print axioms originalPeifferCoordinates51
#print axioms originalPeifferBasisRead51
#print axioms originalPeifferWeight51
#print axioms originalPeifferLHFibre51
#print axioms originalPeifferUpRead51

end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
