import HigherReconstruction.LNExpand
import HigherReconstruction.LNAction
/-! Actual correction to a return homotopy on a *given* finite
presentation. The higher marked term is the literal two-slot Taylor
image. In particular it is not arbitrary data chosen after transfer. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

variable {δ ε : Mat k A N} {m : Ops k A} {g : A → ℤ} {m' : Ops k B} {g' : B → ℤ}
    {F : List A → Letters k B}

theorem on_tensor (c : CoalChain g g' m m' F) (w : Words k A) :
    taylor F (insertionBar g m w) = taylor m' (expand F w) := by
  have commit : (expand F).comp (insertionBar g m) =
      (insertionBar g' m').comp (expand F) := HHBarMap.ext_word c
  calc
    _ = corestrict (expand F (insertionBar g m w)) :=
        (LinearMap.congr_fun (corestrict_expand F) _).symm
    _ = corestrict (insertionBar g' m' (expand F w)) :=
        congrArg corestrict (LinearMap.congr_fun commit w)
    _ = _ := LinearMap.congr_fun (BarNormalizedDefect.corestrict_insertion g' m') _

theorem slot_closed (c : CoalChain g g' m m' F) (m0 : m [] = 0) (m0' : m' [] = 0)
    (d : Upper δ) (e : Upper ε) (p : IsGrade g (fun _ => 0) (fun _ => 0) 0 δ)
    (u : curved m δ = 0) (v : curved m ε = 0)
    {x : Mat k A N} (dx : diff m δ ε x = 0) :
    diff m' (image F δ) (image F ε) (slot F δ ε x) = 0 := by
  funext i j
  have b := on_tensor c (splice δ ε x i j)
  rw [splice_closed d e p m0 u v dx,map_zero,expand_slot F d e,splice_taylor m' m0'] at b
  exact b.symm

theorem splice_sub (δ ε x y : Mat k A N) (i j : Fin N) :
    splice δ ε (x-y) i j = splice δ ε x i j - splice δ ε y i j := by
  simp only [splice,sandwich,Pi.sub_apply,map_sub,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem slot_return (c : CoalChain g g' m m' F) (m0 : m [] = 0) (m0' : m' [] = 0)
    (d : Upper δ) (e : Upper ε)
    (p : IsGrade g (fun _ => 0) (fun _ => 0) 0 δ)
    (q : IsGrade g (fun _ => 0) (fun _ => 0) 0 ε)
    (u : curved m δ = 0) (v : curved m ε = 0)
    {x y h unit : Mat k A N} (dx : diff m δ ε x = 0) (dy : diff m ε δ y = 0)
    (r : diff m δ δ h = comp m δ ε δ x y - unit) :
    diff m' (image F δ) (image F δ) (slot F δ δ h - doubleSlot F δ ε δ x y) =
      comp m' (image F δ) (image F ε) (image F δ) (slot F δ ε x) (slot F ε δ y)
        - slot F δ δ unit := by
  funext i j
  have a := on_tensor c (splice δ δ h i j)
  rw [splice_action d d p m0 u u,r,splice_sub,map_sub,expand_slot F d d] at a
  have b := on_tensor c (twice δ ε δ x y i j)
  rw [twice_action d e d p q m0 u v u dx dy,expand_double F d e d,map_add] at b
  rw [← splice_taylor m' m0',splice_sub,map_sub,← a,b,twice_taylor m' m0']
  simp only [Pi.sub_apply,slot]
  abel

#print axioms slot_closed
#print axioms slot_return

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
