import HigherReconstruction.PaperJoins.Sec025COSActualPhysicalTaylorFromRho

/-! Relative adapter for an honestly graded PHYSICAL reduced-bar unit.
The external quasi is on its literal length-one/length-one block. Its ordinary
cohomological content is written as the two elementwise conditions for
the original ρ¹, with zero source differential, not as UnitData.quasi or
a separate quasi-isomorphism. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open PointRecovery PointRecovery.Morita DiagonalTower DiagonalEnriched Characteristic.Unfold
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ}
  {u : O → A} {m : Ops k A} {C : Category.{0,0,1} k} {objects : O → C.Obj}

def originalCOS_singletonPath21 (H : Incidence A O) (i j : O) :
    HomLabel H i j → OriginalPositivePath21 H i j := fun a =>
  ⟨[a.val],.cons a.property.1 a.property.2 (.nil j),by simp⟩

/-- Embed a homogeneous ordinary morphism as one letter in the SOURCE,
apply the physical bar functor, then project to one TARGET letter. -/
def originalCOS_physicalUnaryLetters21 (D : Grid C objects) (rho : PhysicalPositiveRho21 k H D.inc)
    (i j : O) : (HomLabel H i j →₀ k) →ₗ[k] Letters k D.Key :=
  (corestrict : Words k D.Key →ₗ[k] Letters k D.Key).comp
    ((originalPositiveIntoWords21 k D.inc i j).comp
      ((rho i j).comp (Finsupp.lmapDomain k k (originalCOS_singletonPath21 H i j))))

def originalCOS_physicalUnaryApp21 (D : Grid C objects) (g : A → ℤ)
    (rho : PhysicalPositiveRho21 k H D.inc) (i j : O) (n : ℤ) :
    (zeroCode k (labels H g i j)).X n →ₗ[k] cell C objects i j n :=
  (D.read i j n).comp ((originalCOS_physicalUnaryLetters21 D rho i j).comp
    (Fiber k (labels H g i j) (n-1)).subtype)

theorem originalCOS_physicalUnary_eq21 (D : Grid C objects) (rho : PhysicalPositiveRho21 k H D.inc)
    (gr : actualCOSPhysicalDegreeZero21 D g rho) (i j : O) :
    (unary (encode D (actualCOS_directPhysicalRows21 D g rho))).comp (mixed H i j) =
      originalCOS_physicalUnaryLetters21 D rho i j := by
  apply Finsupp.lhom_ext
  intro a c
  have at1 : ((unary (encode D (actualCOS_directPhysicalRows21 D g rho))).comp (mixed H i j))
        (Finsupp.single a (1:k)) = originalCOS_physicalUnaryLetters21 D rho i j (Finsupp.single a 1) := by
    let y := originalCOS_singletonPath21 H i j a
    have pa : H.Path i j [a.val] := y.property.1
    have ne : [a.val] ≠ [] := by simp
    have eq := actualCOS_directPhysicalRows_read21 D rho gr pa ne
    rw [actualCOSPhysicalOutput_on21 H D.inc rho pa ne] at eq
    change unary (encode D (actualCOS_directPhysicalRows21 D g rho)) (mixed H i j (Finsupp.single a 1)) =
      corestrict (originalPositiveIntoWords21 k D.inc i j
        (rho i j ((Finsupp.lmapDomain k k (originalCOS_singletonPath21 H i j)) (Finsupp.single a 1))))
    rw [mixed,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,unary_single,
      Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    exact eq.symm
  have hs : Finsupp.single a c = c • Finsupp.single a (1:k) := by simp
  rw [hs]
  simpa only [map_smul] using congrArg (fun z : Letters k D.Key => c • z) at1

theorem originalCOS_physicalFirstMap_eq21 (D : Grid C objects) (rho : PhysicalPositiveRho21 k H D.inc)
    (gr : actualCOSPhysicalDegreeZero21 D g rho) (i j : O) (n : ℤ)
    (v : (zeroCode k (labels H g i j)).X n) :
    firstMap D (actualCOS_directPhysicalRows21 D g rho) i j n v =
      originalCOS_physicalUnaryApp21 D g rho i j n v :=
  congrArg (D.read i j n) (LinearMap.congr_fun (originalCOS_physicalUnary_eq21 D rho gr i j) v.val)

/-- The external Prop. 3.5/Lemma 3.9 gives a quasi-isomorphism on
the original Homs. These hypotheses on the SAME source/target first component
are exactly that assertion, for minimal source and the cohomological indexing
of DiagonalTower. The proof never changes the pair of objects. -/
def originalCOS_unitData_from_single_bar_map21 (D : Grid C objects) (W : Objectwise H g u m)
    (rho : PhysicalPositiveRho21 k H D.inc) (gr : actualCOSPhysicalDegreeZero21 D g rho)
    (chain : ∀ i j, (rho i j).comp (actualPositiveSignedBar21 H g m i j) =
      (actualPositiveSignedBar21 D.inc D.g D.raw i j).comp (rho i j))
    (coal : ∀ i j, (actualCOSColoredCoproduct21 k D.inc i j).comp (rho i j) =
      (actualCOSColoredCutMap21 H D.inc rho i j).comp (actualCOSColoredCoproduct21 k H i j))
    (unit : ∀ i, originalCOS_physicalUnaryApp21 D g rho i i 0
      (unitCell _ (W.corner_unit i) (W.corner_unit_degree i)) = C.dg.id (objects i))
    (higher : ∀ (w : List A) (i j : O) (p : H.Path i j w) (ne : w ≠ []),
      (∃ x, u x ∈ w) → w.length ≠ 1 →
      corestrict (originalPositiveIntoWords21 k D.inc i j (rho i j (Finsupp.single ⟨w,p,ne⟩ 1))) = 0)
    (lift : ∀ i j (n : ℤ) (y : cell C objects i j (n+1)),
      (C.dg.hom (objects j) (objects i)).d (n+1) y = 0 →
      ∃ x : (zeroCode k (labels H g i j)).X (n+1),
      ∃ z : cell C objects i j n, originalCOS_physicalUnaryApp21 D g rho i j (n+1) x +
        (C.dg.hom (objects j) (objects i)).d n z = y)
    (detect : ∀ i j (n : ℤ) (x : (zeroCode k (labels H g i j)).X (n+1)),
      (∃ z : cell C objects i j n, (C.dg.hom (objects j) (objects i)).d n z =
        originalCOS_physicalUnaryApp21 D g rho i j (n+1) x) → x = 0) :
    UnitData D W := by
  let f := actualCOS_directPhysicalRows21 D g rho
  have rows : Rows H g m D.raw (encode D f) := by
    apply (rows_neg_iff (H:=H) (g:=g) (m:=m) (n:=D.raw) (F:=encode D f)).mp
    intro i j w p ne
    have eq := congrArg (fun v : Words k D.Key => corestrict v)
      (actualCOS_dg_from_one_graded_physical_map21 D W rho gr chain coal p ne)
    change (corestrict.comp (expand (encode D f))) (insertionBar g (-m) (word w)) =
      (corestrict.comp (insertionBar D.g (-D.raw))) (expand (encode D f) (word w)) at eq
    simpa only [BarVariation.corestrict_expand, BarNormalizedDefect.corestrict_insertion] using eq
  refine ⟨f, ?_, ?_, rows, ?_⟩
  · intro i
    let v : (zeroCode k (labels H g i i)).X 0 := unitCell _ (W.corner_unit i) (W.corner_unit_degree i)
    have e := (originalCOS_physicalFirstMap_eq21 D rho gr i i 0 v).trans (unit i)
    have z := first_put D f i i 0 v
    change unary (encode D f) (mixed H i i (Finsupp.single (W.corner_unit i) 1)) =
      D.put i i 0 (firstMap D f i i 0 v) at z
    rw [mixed,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,unary_single] at z
    exact z.trans (congrArg (D.put i i 0) e)
  · intro w i j p ne hit hn
    change D.read i j (degree g w+1) _ = 0
    rw [higher w i j p ne hit hn,map_zero]
  · intro i j
    constructor
    · intro n y hy
      obtain ⟨x,z,hz⟩ := lift i j n y hy
      refine ⟨x,rfl,z,?_⟩
      change firstMap D f i j (n+1) x + _ = y
      exact (congrArg (fun b => b + (C.dg.hom (objects j) (objects i)).d n z)
        (originalCOS_physicalFirstMap_eq21 D rho gr i j (n+1) x)).trans hz
    · rintro n x _ ⟨z,hz⟩
      have h : x = 0 := detect i j n x ⟨z,hz.trans (originalCOS_physicalFirstMap_eq21 D rho gr i j (n+1) x)⟩
      subst x
      exact ⟨0,rfl⟩

#print axioms originalCOS_physicalUnary_eq21
#print axioms originalCOS_physicalFirstMap_eq21
#print axioms originalCOS_unitData_from_single_bar_map21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end