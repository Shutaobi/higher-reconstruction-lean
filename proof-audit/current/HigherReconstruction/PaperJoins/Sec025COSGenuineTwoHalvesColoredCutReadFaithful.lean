import HigherReconstruction.PaperJoins.Sec025COSTrueVertexCoproductTwoReads
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Data.Finsupp.ToDFinsupp

/-! Reading both complete halves of a genuine proper cut loses no
middle vertex. This is not a statement about either cogenerator alone. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open BarTriangular
open scoped Classical TensorProduct DirectSum
variable {A O : Type}

private abbrev CutPairLabel21 (H : Incidence A O) (i j : O) :=
  Σ t : O, OriginalPositivePath21 H i t × OriginalPositivePath21 H t j

private def cutPairWord21 (H : Incidence A O) (i j : O) (s : CutPairLabel21 H i j) :
    FreeMonoid A × FreeMonoid A :=
  (FreeMonoid.ofList s.2.1.val,FreeMonoid.ofList s.2.2.val)

private theorem rightStart21 {H : Incidence A O} {i j t t' : O} {w : List A}
    (p : H.Path t i w) (q : H.Path t' j w) (ne : w ≠ []) : t=t' := by
  cases w with
  | nil => exact (ne rfl).elim
  | cons a v =>
    have head {x y : O} (b : H.Path x y (a::v)) : H.source a=x := by
      cases b with | cons hs _ _ => exact hs
    exact (head p).symm.trans (head q)

private theorem cutPairWord_injective21 (H : Incidence A O) (i j : O) :
    Function.Injective (cutPairWord21 H i j) := by
  rintro ⟨t,l,r⟩ ⟨t',l',r'⟩ h
  have hl : l.val=l'.val := congrArg FreeMonoid.toList (congrArg Prod.fst h)
  have hr : r.val=r'.val := congrArg FreeMonoid.toList (congrArg Prod.snd h)
  have qr : H.Path t' j r.val := hr.symm ▸ r'.property.1
  have same := rightStart21 r.property.1 qr r.property.2
  subst t'
  cases (Subtype.ext hl : l=l')
  cases (Subtype.ext hr : r=r')
  rfl

private def unpackColoredCut21 (k : Type) [Field k] (H : Incidence A O) (i j : O) :
    (CutPairLabel21 H i j →₀ k) ≃ₗ[k] ActualProperCutSpace21 k H i j :=
  (_root_.sigmaFinsuppLequivDFinsupp (η := fun t : O =>
    OriginalPositivePath21 H i t × OriginalPositivePath21 H t j) (N:=k) k).trans
    (DFinsupp.mapRange.linearEquiv (fun t : O =>
      (_root_.finsuppTensorFinsupp' k (OriginalPositivePath21 H i t) (OriginalPositivePath21 H t j)).symm))

private theorem unpackColoredCut_single21 {k : Type} [Field k] (H : Incidence A O) (i j t : O)
    (l : OriginalPositivePath21 H i t) (r : OriginalPositivePath21 H t j) (c : k) :
    unpackColoredCut21 k H i j (Finsupp.single ⟨t,(l,r)⟩ c) =
      DirectSum.lof k _ _ t (Finsupp.single l 1 ⊗ₜ[k] Finsupp.single r c) := by
  let B := fun t : O => (_root_.finsuppTensorFinsupp' k
    (OriginalPositivePath21 H i t) (OriginalPositivePath21 H t j)).symm
  let V := _root_.sigmaFinsuppLequivDFinsupp (η := fun t : O =>
    OriginalPositivePath21 H i t × OriginalPositivePath21 H t j) (N:=k) k
  have uv : V (Finsupp.single ⟨t,(l,r)⟩ c) = DirectSum.lof k _ _ t (Finsupp.single (l,r) c) :=
    _root_.sigmaFinsuppEquivDFinsupp_single (η := fun x : O =>
      OriginalPositivePath21 H i x × OriginalPositivePath21 H x j) ⟨t,(l,r)⟩ c
  change DirectSum.lmap (fun t => (B t).toLinearMap) (V _) = _
  rw [uv,DirectSum.lmap_lof]
  exact congrArg (DirectSum.lof k O _ t)
    (_root_.finsuppTensorFinsupp'_symm_single_eq_single_one_tmul k _ _ (l,r) c)

private theorem cutIntoWords_single21 {k : Type} [Field k] (H : Incidence A O) (i j : O)
    (p : OriginalPositivePath21 H i j) (c : k) :
    originalPositiveIntoWords21 k H i j (Finsupp.single p c) = Finsupp.single (FreeMonoid.ofList p.val) c := by
  change Finsupp.mapDomain (fun w : OriginalPositivePath21 H i j => FreeMonoid.ofList w.val)
    (Finsupp.single p c) = _
  exact Finsupp.mapDomain_single

theorem actualCOSColoredCutRead_intoWords_injective21 (k : Type) [Field k] (H : Incidence A O) (i j : O) :
    Function.Injective (actualCOSColoredCutRead21 H (fun x y => originalPositiveIntoWords21 k H x y) i j) := by
  let U := unpackColoredCut21 k H i j
  let R := actualCOSColoredCutRead21 H (fun x y => originalPositiveIntoWords21 k H x y) i j
  let T := _root_.finsuppTensorFinsupp' k (FreeMonoid A) (FreeMonoid A)
  have atom (s : CutPairLabel21 H i j) (c : k) :
      T (R (U (Finsupp.single s c))) = Finsupp.single (cutPairWord21 H i j s) c := by
    obtain ⟨t,l,r⟩ := s
    change _root_.finsuppTensorFinsupp' k _ _ (actualCOSColoredCutRead21 H _ i j
      (unpackColoredCut21 k H i j (Finsupp.single ⟨t,(l,r)⟩ c))) = _
    rw [unpackColoredCut_single21]
    simp only [actualCOSColoredCutRead21,DirectSum.toModule_lof,TensorProduct.map_tmul,cutPairWord21]
    have pair := congrArg₂ (fun x y : FreeMonoid A →₀ k => x ⊗ₜ[k] y)
      (cutIntoWords_single21 H i t l (1:k)) (cutIntoWords_single21 H t j r c)
    exact (congrArg T pair).trans
      ((_root_.finsuppTensorFinsupp'_single_tmul_single k (FreeMonoid A) (FreeMonoid A)
        (FreeMonoid.ofList l.val) (FreeMonoid.ofList r.val) (1:k) c).trans
        (congrArg (Finsupp.single (FreeMonoid.ofList l.val,FreeMonoid.ofList r.val)) (one_mul c)))
  have comm : T.toLinearMap.comp (R.comp U.toLinearMap) = Finsupp.lmapDomain k k (cutPairWord21 H i j) := by
    apply Finsupp.lhom_ext
    intro s c
    exact (atom s c).trans Finsupp.mapDomain_single.symm
  have read (f : CutPairLabel21 H i j →₀ k) :
      T (R (U f)) = Finsupp.mapDomain (cutPairWord21 H i j) f := LinearMap.congr_fun comm f
  intro x y eq
  obtain ⟨p,rfl⟩ := U.surjective x
  obtain ⟨q,rfl⟩ := U.surjective y
  exact congrArg U (Finsupp.mapDomain_injective (cutPairWord_injective21 H i j)
    ((read p).symm.trans ((congrArg T eq).trans (read q))))

/-- In particular a colored cut square of linear maps is determined
on every genuine source path by reading *both full words*. -/
theorem actualCOSColoredCut_fromPositiveAtoms_ext21 {k B : Type} [Field k] (H : Incidence A O)
    (K : Incidence B O) (i j : O) (f f' : ActualPositiveHom21 k K i j →ₗ[k] ActualProperCutSpace21 k H i j)
    (h : ∀ a : OriginalPositivePath21 K i j,
      actualCOSColoredCutRead21 H (fun x y => originalPositiveIntoWords21 k H x y) i j (f (Finsupp.single a 1)) =
      actualCOSColoredCutRead21 H (fun x y => originalPositiveIntoWords21 k H x y) i j (f' (Finsupp.single a 1))) :
    f = f' := by
  apply Finsupp.lhom_ext
  intro a c
  have one := actualCOSColoredCutRead_intoWords_injective21 k H i j (h a)
  have sc : Finsupp.single a c = c • Finsupp.single a (1:k) := by simp
  rw [sc,map_smul,map_smul,one]

#print axioms actualCOSColoredCutRead_intoWords_injective21
#print axioms actualCOSColoredCut_fromPositiveAtoms_ext21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end