import HigherReconstruction.DiagonalSelectedIndexedAnchors
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap Characteristic.Unfold
open DiagonalTower
variable {k A O : Type} [Field k] {H : Incidence A O} {x : O}
  {J : ℤ → Type}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

variable (P : AnchoredArrow k A (Sigma J) H x)
  (g : A → ℤ) (V : P.Valid g (susp J))

/-- The actual unary map on the diagonal corner of the same full table,
with integer degree n read from suspended degree n-1. -/
def cornerFirst : Chain (zeroCode k (susp J))
    (zeroCode k (g ∘ (Subtype.val : HomLabel H x x → A))) where
  app n := (unary P.arrow).comp (Fiber k (susp J) (n-1)).subtype |>.codRestrict _
    (fun a => (P.coherent g (susp J) V (n-1)).toCycle a.val a.property |>.1)
  comm n a := by simp [zeroCode]

theorem cornerFirst_bijective (M : Minimal (g ∘ (Subtype.val : HomLabel H x x → A)) P.target)
    (n : ℤ) : Function.Bijective ((cornerFirst P g V).app n) := by
  have zero (y : Letters k (HomLabel H x x)) : unary P.target y = 0 := by
    change Finsupp.linearCombination k (fun i => P.target [i]) y = 0
    rw [show (fun i => P.target [i]) = 0 from funext M.unary]
    simp
  have Q := P.coherent g (susp J) V (n-1)
  refine ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro a h
    have hh : unary P.arrow a.val = unary P.target 0 := by
      rw [map_zero]
      exact congrArg Subtype.val h
    exact Subtype.ext (Q.reflect a.val a.property 0 (Submodule.zero_mem _) hh)
  · intro y
    obtain ⟨a,ha,z,_,eq⟩ := Q.onto y.val y.property (zero _)
    refine ⟨⟨a,ha⟩,Subtype.ext ?_⟩
    change unary P.arrow a = y.val
    let yy : Letters k (HomLabel H x x) := y.val
    have hz := congrArg (fun a : Letters k (HomLabel H x x) => yy + a) (zero z)
    exact eq.trans (hz.trans (add_zero yy))

theorem cornerFirst_quasi (M : Minimal (g ∘ (Subtype.val : HomLabel H x x → A)) P.target) :
    Quasi (cornerFirst P g V) := by
  constructor
  · intro n y _
    obtain ⟨a,h⟩ := (cornerFirst_bijective P g V M (n+1)).surjective y
    exact ⟨a,rfl,0,by simpa [zeroCode] using h⟩
  · rintro n a _ ⟨w,hw⟩
    have h := (cornerFirst_bijective P g V M (n+1)).injective
      (show (cornerFirst P g V).app (n+1) a = (cornerFirst P g V).app (n+1) 0 from
        (show (cornerFirst P g V).app (n+1) a = 0 from hw.symm).trans (map_zero _).symm)
    exact ⟨0,h.symm⟩

#print axioms cornerFirst_bijective
#print axioms cornerFirst_quasi
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
