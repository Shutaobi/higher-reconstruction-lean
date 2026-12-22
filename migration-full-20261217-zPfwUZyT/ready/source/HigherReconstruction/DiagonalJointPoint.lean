import HigherReconstruction.DiagonalJointRetraction

/-! # The actual map on primitive cohomology is an equivalence -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
namespace BarArrow
open Arity
variable {F : BarArrow X Y}
namespace Contraction
variable (L : Contraction F)
variable {n : ℕ} {a : Op k A} {b : Op k B}

theorem isLetter {w : Words k B} (hw : w ∈ AlgebraBar.prim k h p) :
    letter (corestrict w) = w := by
  obtain ⟨x,hx⟩ := hw.2
  rw [← hx,cogenerator]

theorem primG {w : Words k B} (hw : w ∈ AlgebraBar.prim k h p) :
    L.G w ∈ AlgebraBar.prim k g p :=
  ⟨L.gradeG hw.1,corestrict (L.G w),by rw [L.letterG,isLetter hw]⟩

theorem primH {w : Words k B} (hw : w ∈ AlgebraBar.prim k h p) :
    L.H w ∈ AlgebraBar.prim k h (p-1) :=
  ⟨by rw [sub_eq_add_neg];exact L.gradeH hw.1,corestrict (L.H w),by rw [L.letterH,isLetter hw]⟩

theorem bG {w : Words k B} (hw : w ∈ AlgebraBar.prim k h p) :
    X.b (L.G w) = L.G (Y.b w) := by
  apply L.inj
  have sq : ∀ x, Y.b (Y.b x) = 0 := fun x => LinearMap.congr_fun Y.square x
  have e := congrArg Y.b (L.hom w (isLetter hw))
  rw [map_add,sq,zero_add,map_sub,F.chain] at e
  have j := L.hom (Y.b w) (isLetter (Y.b_prim hw))
  rw [sq,map_zero,add_zero] at j
  have k := e.symm.trans j
  exact sub_right_injective k

include L in
theorem point_bijective (p : ℤ) : Function.Bijective (F.pointMap p) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x ex
    induction x using Quotient.inductionOn with
    | _ x =>
      change Y.point p (F.pointCycle p x) = 0 at ex
      rw [← map_zero (Y.point p),Y.point_eq] at ex
      erw [sub_zero] at ex
      obtain ⟨w,hw,he⟩ := ex
      change Y.b w = F.f x.val at he
      change X.point p x = 0
      rw [← map_zero (X.point p),X.point_eq]
      erw [sub_zero]
      exact ⟨L.G w,L.primG hw,(L.bG hw).trans (by rw [he,L.retract];rfl)⟩
  · intro y
    induction y using Quotient.inductionOn with
    | _ y =>
      have c : Y.b y.val = 0 := y.property.2
      let x : X.pointCycles p := ⟨L.G y.val,L.primG y.property.1,
        (L.bG y.property.1).trans (by rw [c,map_zero])⟩
      refine ⟨X.point p x,?_⟩
      change Y.point p (F.pointCycle p x) = Y.point p y
      symm
      apply (Y.point_eq _ _).mpr
      have e := L.hom y.val (isLetter y.property.1)
      rw [c,map_zero,add_zero] at e
      exact ⟨L.H y.val,L.primH y.property.1,e⟩

#print axioms bG
#print axioms point_bijective
end Contraction
end BarArrow
end HigherReconstruction.Characteristic
end
