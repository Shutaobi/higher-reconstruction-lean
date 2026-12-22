import HigherReconstruction.PeifferCountFrames
import HigherReconstruction.PeifferCountConvolution
/-! # Arbitrary path vertices carry the +d, signed suspended products internally -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge.HomogeneousFrame
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect Characteristic.Unfold DiagonalEnriched
open scoped Classical
universe u w
variable {k : Type u} [Field k] (D : DiagonalDGA.Algebra.{u,w} k)
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 200000


theorem map_d (n : ℤ) (x : D.c.X n) :
    code D (n+1) (D.c.d n x) = unary (entries D) (code D n x) := by
  have h : (code D (n+1)).comp (D.c.d n) = (unary (entries D)).comp (code D n) := by
    apply (Module.Free.chooseBasis k (D.c.X n)).ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,code_one,unary_single]
    rfl
  exact LinearMap.congr_fun h x

theorem product {p q n : ℤ} (h : p+q=n) (x : D.c.X p) (y : D.c.X q) :
    code D n (koszulSign k (p-1) • D.m h x y) =
      taylor (entries D) (letter (code D p x) * letter (code D q y)) := by
  have l : ((koszulSign k (p-1) • D.m h).compr₂ (code D n)) =
      (bil (entries D)).compl₁₂ (code D p) (code D q) := by
    apply (Module.Free.chooseBasis k (D.c.X p)).ext
    intro i
    apply (Module.Free.chooseBasis k (D.c.X q)).ext
    intro j
    change code D n (koszulSign k (p-1) •
        D.m h (Module.Free.chooseBasis k (D.c.X p) i)
          (Module.Free.chooseBasis k (D.c.X q) j)) =
      bil (entries D) (code D p (Module.Free.chooseBasis k (D.c.X p) i))
        (code D q (Module.Free.chooseBasis k (D.c.X q) j))
    rw [code_one,code_one,bil_single]
    subst n
    rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun l x) y

def presented : Presented D (g D) (entries D) where
  frame n := (frameInv D n).symm
  d := map_d D
  mul := product D
  zero := rfl
  higher w h := by
    match w with
    | [] | [_] | [_,_] => simp at h
    | _ :: _ :: _ :: _ => rfl

#print axioms presented

end HigherReconstruction.ContactDescent.Small.Bridge.HomogeneousFrame

