import HigherReconstruction.PaperJoins.Sec025COSTotalizeActualDegreewisePositiveFunctor
import HigherReconstruction.PeifferBarBound

/-! The physical arity coderivation restricts to the actual degree n+1
bar block, on both source and a nonminimal dg target. Commutation of the
degreewise functor with these actual restricted differentials suffices for
the total chain equation seen by the submission adapter. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open BarTriangular BarVariation BarCoderivation HHBarMap
open scoped Classical
variable {k A B O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {m : Ops k A}

theorem originalCOS_positiveBar_atom_degree21
    (wt : PeifferBar.Weight g m)
    (typed : ∀ {w i j}, H.Path i j w → ∀ a ∈ (m w).support, H.source a = i ∧ H.target a = j)
    {i j : O} (a : OriginalPositivePath21 H i j) :
    actualPositiveSignedBar21 H g m i j (Finsupp.single a 1) ∈
      actualPositiveDegreeSlice21 k H g i j (degree g a.val+1) := by
  let b := actualPositiveSignedBar21 H g m i j (Finsupp.single a 1)
  apply (Finsupp.mem_supported k _).mpr
  intro w hw
  have inj : Function.Injective (fun z : OriginalPositivePath21 H i j => FreeMonoid.ofList z.val) := by
    intro x y e
    exact Subtype.ext (congrArg FreeMonoid.toList e)
  have e : originalPositiveIntoWords21 k H i j b (FreeMonoid.ofList w.val) = b w :=
    Finsupp.mapDomain_apply inj _ _
  have ne : FreeMonoid.ofList w.val ∈ (originalPositiveIntoWords21 k H i j b).support := by
    apply Finsupp.mem_support_iff.mpr
    rw [e]
    exact Finsupp.mem_support_iff.mp hw
  change FreeMonoid.ofList w.val ∈
    (originalPositiveIntoWords21 k H i j (actualPositiveSignedBar21 H g m i j (Finsupp.single a 1))).support at ne
  rw [actualPositiveSignedBar_read21 typed] at ne
  have val : insertionBar g (-m) (word a.val) ∈
      BarTriangular.Homogeneous k g (degree g a.val+1) := by
    rw [signed_insert,LinearMap.neg_apply]
    exact (BarTriangular.Homogeneous k g _).neg_mem (PeifferBar.weight_insert wt a.val)
  exact (Finsupp.mem_supported k _).mp val ne

def originalCOS_positiveBar_degreeMap21
    (wt : PeifferBar.Weight g m)
    (typed : ∀ {w i j}, H.Path i j w → ∀ a ∈ (m w).support, H.source a = i ∧ H.target a = j)
    (i j : O) (n : ℤ) : actualPositiveDegreeSlice21 k H g i j n →ₗ[k]
      actualPositiveDegreeSlice21 k H g i j (n+1) := by
  let V := actualPositiveDegreeSlice21 k H g i j n
  let T := actualPositiveDegreeSlice21 k H g i j (n+1)
  let d := actualPositiveSignedBar21 H g m i j
  refine (d.comp V.subtype).codRestrict T ?_
  intro x
  change d x.val ∈ T
  have hx : (∑ a ∈ x.val.support, Finsupp.single a (x.val a)) = x.val := Finsupp.sum_single x.val
  have e : d x.val = ∑ a ∈ x.val.support, d (Finsupp.single a (x.val a)) :=
    (congrArg d hx.symm).trans (map_sum d _ _)
  rw [e]
  apply T.sum_mem
  intro a ha
  have hdeg : degree g a.val = n := (Finsupp.mem_supported k _).mp x.property ha
  have ha1 := originalCOS_positiveBar_atom_degree21 wt typed a
  rw [hdeg] at ha1
  have hs : Finsupp.single a (x.val a) = (x.val a) • Finsupp.single a (1:k) := by simp
  rw [hs,map_smul]
  exact T.smul_mem _ ha1

theorem originalCOS_totalize_positive_chain21
    {G : Incidence B O} {h : B → ℤ} {t : Ops k B}
    (wt : PeifferBar.Weight g m)
    (typed : ∀ {w i j}, H.Path i j w → ∀ a ∈ (m w).support, H.source a = i ∧ H.target a = j)
    (wt' : PeifferBar.Weight h t)
    (typed' : ∀ {w i j}, G.Path i j w → ∀ a ∈ (t w).support, G.source a = i ∧ G.target a = j)
    (r : ∀ i j n, actualPositiveDegreeSlice21 k H g i j n →ₗ[k] actualPositiveDegreeSlice21 k G h i j n)
    (sq : ∀ i j n x, r i j (n+1) (originalCOS_positiveBar_degreeMap21 wt typed i j n x) =
      originalCOS_positiveBar_degreeMap21 wt' typed' i j n (r i j n x))
    (i j : O) :
    (originalCOS_totalizePositive21 H G g h r i j).comp (actualPositiveSignedBar21 H g m i j) =
      (actualPositiveSignedBar21 G h t i j).comp (originalCOS_totalizePositive21 H G g h r i j) := by
  apply Finsupp.lhom_ext
  intro a c
  let n := degree g a.val
  let x := actualPositiveSliceAtom21 k H g i j a
  let dx := originalCOS_positiveBar_degreeMap21 wt typed i j n x
  let M := originalCOS_totalizePositive21 H G g h r i j
  let d := actualPositiveSignedBar21 H g m i j
  let d' := actualPositiveSignedBar21 G h t i j
  have ea : M (d (Finsupp.single a 1)) = d' (M (Finsupp.single a 1)) := by
    change M dx.val = d' (M x.val)
    rw [originalCOS_totalizePositive_slice21 H G g h r i j (n+1) dx,
      originalCOS_totalizePositive_slice21 H G g h r i j n x]
    exact congrArg Subtype.val (sq i j n x)
  have c1 : Finsupp.single a c = c • Finsupp.single a (1:k) := by simp
  rw [c1]
  simpa only [map_smul,LinearMap.comp_apply] using congrArg (fun y : ActualPositiveHom21 k G i j => c • y) ea

#print axioms originalCOS_positiveBar_degreeMap21
#print axioms originalCOS_totalize_positive_chain21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end
