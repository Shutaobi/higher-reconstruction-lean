import HigherReconstruction.PaperJoins.Sec053OrdinaryTaylorLiftChainOnActualGenerators

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC

open BarTriangular BarVariation BarCoderivation HHBarMap
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21

variable {k J R : Type} [Field k] [Ring R] [Algebra k R]
variable (M : Model k J R) (hm : ∀ a, M.m [a] = 0)
variable {Y : AlgebraDG k} (p : Words k J →ₗ[k] Y.T) (hp : Taylor M Y.W Y.d p)
private abbrev ptQ : PUnit.{1} := PUnit.unit

private theorem samePointPathQ53 (w : List J) : (OneNativeObject.incidence J).Path ptQ ptQ w := by
  induction w with
  | nil => exact .nil _
  | cons a w ih => exact .cons (a:=a) rfl rfl ih

/-- Equality of linear maps on the whole real unit-ideal quotient, not only
on individual generators. The source differential in the native convention is -q. -/
theorem originalTaylorLift_signedChainOnQuotient53 :
    (originalChosenTaylorLift53 (Y:=Y) M p hm hp).comp
        (-(originalCobarQuotD21 (OneNativeObject.objectwise M hm) ptQ ptQ)) =
      Y.d.comp (originalChosenTaylorLift53 (Y:=Y) M p hm hp) := by
  let H := OneNativeObject.incidence J
  let V := OneNativeObject.objectwise M hm
  let X := originalUnitCarrier53 M hm
  let L := originalChosenTaylorLift53 (Y:=Y) M p hm hp
  let q := originalCobarQuotD21 V ptQ ptQ
  let mul := actualOriginalQuotPaste21 V ptQ ptQ ptQ
  let eta := chosenGeneratorRow53 M hm
  let Good (x : X) : Prop := L ((-q) x) = Y.d (L x)
  have gen (w : List J) : Good (eta (word w)) :=
    (originalTaylorLift_signedGeneratorChain53 (Y:=Y) M hm p hp w).trans
      (congrArg Y.d (originalTaylorLift_readsGenerator53 (Y:=Y) M hm p hp w)).symm
  have vertex : Good (cls V (empty H ptQ)) := by
    have h : Good (chosenGeneratorRow53 M hm (word [M.u])) := gen [M.u]
    rw [chosenGenerator_mark53] at h
    exact h
  have lp (x y : X) : L (mul x y) = L x * L y :=
    originalTaylorQuotRead_paste53 (Y:=Y) M V p hp ptQ ptQ ptQ x y
  have step (n : ℤ) (x y : X) (hx : x ∈ originalCobarSlice21 V ptQ ptQ n)
      (ox : Good x) (oy : Good y) : Good (mul x y) := by
    have dmul : (-q) (mul x y) =
        mul ((-q) x) y + koszulSign k n • mul x ((-q) y) := by
      simpa only [LinearMap.neg_apply, map_neg, smul_neg, neg_add] using
        congrArg (fun z : X => -z) (originalCobarQuotD_signedPaste21 V ptQ ptQ ptQ n x y hx)
    have dx : L ((-q) x) = Y.d (L x) := ox
    have dy : L ((-q) y) = Y.d (L y) := oy
    have lx : L x ∈ Y.W n := originalTaylorQuotRead_grade53 (Y:=Y) M V p hp ptQ ptQ n hx
    calc
      L ((-q) (mul x y)) = L (mul ((-q) x) y + koszulSign k n • mul x ((-q) y)) := congrArg L dmul
      _ = L ((-q) x) * L y + koszulSign k n • (L x * L ((-q) y)) := by
        simp only [map_add, map_smul, lp]
      _ = Y.d (L x) * L y + koszulSign k n • (L x * Y.d (L y)) := by rw [dx,dy]
      _ = Y.d (L x * L y) := (Y.valid.leibniz (i:=n) lx (L y)).symm
      _ = Y.d (L (mul x y)) := congrArg Y.d (lp x y).symm
  have allWords : ∀ (ws : List (List J)) (h : ∀ b ∈ ws, b ≠ []),
      Good (cls V (⟨ws,h,samePointPathQ53 ws.flatten⟩ : Macro H ptQ ptQ)) := by
    intro ws
    induction ws with
    | nil => intro _; exact vertex
    | cons w ws ih =>
      intro h
      have nw : w ≠ [] := h w List.mem_cons_self
      have tail : ∀ b ∈ ws, b ≠ [] := fun b hb => h b (List.mem_cons_of_mem _ hb)
      let P : Macro H ptQ ptQ := block w (samePointPathQ53 w) nw
      let T : Macro H ptQ ptQ := ⟨ws,tail,samePointPathQ53 ws.flatten⟩
      let V' : Macro H ptQ ptQ := ⟨w::ws,h,samePointPathQ53 (w::ws).flatten⟩
      have single : cls V P = eta (word w) :=
        (chosenGenerator_positive53 M hm w nw (samePointPathQ53 w)).symm
      have grade : cls V P ∈ originalCobarSlice21 V ptQ ptQ (degree M.g w+1) := by
        rw [single]; exact chosenGenerator_grade53 M hm w
      have oneOK : Good (cls V P) := single.symm ▸ gen w
      have tailOK : Good (cls V T) := ih tail
      have ans := step (degree M.g w+1) (cls V P) (cls V T) grade oneOK tailOK
      have shape : paste P T = V' := Subtype.ext rfl
      have named : mul (cls V P) (cls V T) = cls V V' :=
        (actualRowPaste_cls39 V P T).trans (congrArg (fun z : Macro H ptQ ptQ => cls V z) shape)
      exact named ▸ ans
  let raw := (unitSpan V ptQ ptQ).mkQ
  let dL := L.comp (-q)
  let Ld := Y.d.comp L
  have eq : dL.comp raw = Ld.comp raw := by
    apply Finsupp.lhom_ext
    intro P c
    have unit : (dL.comp raw) (Finsupp.single P 1) =
        (Ld.comp raw) (Finsupp.single P 1) := allWords P.val P.property.1
    have scale : Finsupp.single P c = c • Finsupp.single P (1:k) := by
      rw [Finsupp.smul_single',mul_one]
    rw [scale, map_smul, map_smul]
    exact congrArg (fun z : Y.T => c • z) unit
  apply LinearMap.ext
  intro x
  obtain ⟨a,ha⟩ := (unitSpan V ptQ ptQ).mkQ_surjective x
  exact (congrArg dL ha.symm).trans ((LinearMap.congr_fun eq a).trans (congrArg Ld ha))

#print axioms originalTaylorLift_signedChainOnQuotient53
end HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC
end
