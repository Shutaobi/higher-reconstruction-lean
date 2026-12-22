import HigherReconstruction.PaperJoins.Sec025OriginalManyCOSAdapter

/-! Only the genuinely composable, positive bar of one original Hom.
No global Words coextension, ghost empty colour, or hypothesis on off-paths. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open PointRecovery.Morita BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical

variable {k A O : Type} [Field k]

abbrev OriginalPositivePath21 (H : Incidence A O) (i j : O) :=
  {w : List A // H.Path i j w ∧ w ≠ []}

private def pathMonomial21 (H : Incidence A O) (i j : O)
    (a : OriginalPositivePath21 H i j) : FreeMonoid A := FreeMonoid.ofList a.val

private theorem pathMonomial_inj21 (H : Incidence A O) (i j : O) :
    Function.Injective (pathMonomial21 H i j) := by
  intro x y h
  apply Subtype.ext
  exact congrArg FreeMonoid.toList h

def originalPositiveIntoWords21 (k : Type) [Field k] (H : Incidence A O) (i j : O) :
    (OriginalPositivePath21 H i j →₀ k) →ₗ[k] Words k A :=
  Finsupp.lmapDomain k k (pathMonomial21 H i j)

def originalWordsOntoPositive21 (k : Type) [Field k] (H : Incidence A O) (i j : O) :
    Words k A →ₗ[k] (OriginalPositivePath21 H i j →₀ k) :=
  Finsupp.lcomapDomain (R:=k) (M:=k) (pathMonomial21 H i j) (pathMonomial_inj21 H i j)

theorem originalPositiveIntoWords_atom21 (H : Incidence A O) (i j : O)
    (a : OriginalPositivePath21 H i j) :
    originalPositiveIntoWords21 k H i j (Finsupp.single a 1) = word a.val :=
  Finsupp.mapDomain_single

theorem originalPositiveWords_leftInverse21 (H : Incidence A O) (i j : O) :
    Function.LeftInverse (originalWordsOntoPositive21 k H i j)
      (originalPositiveIntoWords21 k H i j) :=
  Finsupp.leftInverse_lcomapDomain_mapDomain (pathMonomial21 H i j) (pathMonomial_inj21 H i j)

/-- Reconstruction is restricted to the original positive endpoint support.
This is not injectivity of a projection on the full uncoloured Words. -/
theorem actualWords_rebuild_positive21 (H : Incidence A O) (i j : O)
    (x : Words k A)
    (hx : ∀ t ∈ x.support, H.Path i j (FreeMonoid.toList t) ∧ FreeMonoid.toList t ≠ []) :
    originalPositiveIntoWords21 k H i j (originalWordsOntoPositive21 k H i j x) = x := by
  apply Finsupp.mapDomain_comapDomain (pathMonomial21 H i j) (pathMonomial_inj21 H i j)
  intro t ht
  exact ⟨⟨FreeMonoid.toList t,hx t ht⟩,rfl⟩

private theorem posBasis_ext21 {I V : Type} [AddCommMonoid V] [Module k V]
    {f q : (I →₀ k) →ₗ[k] V}
    (agree : ∀ a, f (Finsupp.single a 1) = q (Finsupp.single a 1)) : f=q := by
  apply Finsupp.lhom_ext
  intro a c
  have hs : Finsupp.single a c = c • Finsupp.single a (1:k) := by
    simp
  rw [hs]
  simpa only [map_smul] using congrArg (fun v : V => c • v) (agree a)

variable {H : Incidence A O} {g : A → ℤ} {m : Ops k A}
  {C : Category.{0,0,1} k} {objects : O → C.Obj}

/-- Apply the actual EXTERNAL positive bar chain equation, read on an original
path. The other three premises compare physical *generators* of the source
bar differential, target bar differential and coextended ρ, separately;
none is the native chain equation being proved. They are internal coordinate
interfaces, not claims of COS Proposition 3.5 or assumptions on all Words. -/
theorem actualCOS_dg_of_positiveGeneratorReads21 (D : Grid C objects)
    (F : List A → Letters k D.Key) (i j : O)
    (sB : (OriginalPositivePath21 H i j →₀ k) →ₗ[k] (OriginalPositivePath21 H i j →₀ k))
    (tB : (OriginalPositivePath21 D.inc i j →₀ k) →ₗ[k] (OriginalPositivePath21 D.inc i j →₀ k))
    (rho : (OriginalPositivePath21 H i j →₀ k) →ₗ[k] (OriginalPositivePath21 D.inc i j →₀ k))
    (external_chain : rho.comp sB = tB.comp rho)
    (source_read : ∀ a : OriginalPositivePath21 H i j,
      originalPositiveIntoWords21 k H i j (sB (Finsupp.single a 1)) =
        insertionBar g (-m) (word a.val))
    (target_read : ∀ a : OriginalPositivePath21 D.inc i j,
      originalPositiveIntoWords21 k D.inc i j (tB (Finsupp.single a 1)) =
        insertionBar D.g (-D.raw) (word a.val))
    (rho_read : ∀ a : OriginalPositivePath21 H i j,
      originalPositiveIntoWords21 k D.inc i j (rho (Finsupp.single a 1)) =
        expand F (word a.val))
    {w : List A} (p : H.Path i j w) (ne : w ≠ []) :
    expand F (insertionBar g (-m) (word w)) =
      insertionBar D.g (-D.raw) (expand F (word w)) := by
  let S := originalPositiveIntoWords21 k H i j
  let T := originalPositiveIntoWords21 k D.inc i j
  have hT : T.comp tB = (insertionBar D.g (-D.raw)).comp T := by
    apply posBasis_ext21
    intro a
    exact (target_read a).trans (congrArg (insertionBar D.g (-D.raw))
      (originalPositiveIntoWords_atom21 (k:=k) D.inc i j a).symm)
  have hR : T.comp rho = (expand F).comp S := by
    apply posBasis_ext21
    intro a
    exact (rho_read a).trans (congrArg (expand F)
      (originalPositiveIntoWords_atom21 (k:=k) H i j a).symm)
  let a : OriginalPositivePath21 H i j := ⟨w,p,ne⟩
  let x : OriginalPositivePath21 H i j →₀ k := Finsupp.single a 1
  have src : S (sB x) = insertionBar g (-m) (word w) := source_read a
  have endR : T (rho x) = expand F (word w) := rho_read a
  calc
    expand F (insertionBar g (-m) (word w)) = expand F (S (sB x)) :=
      congrArg (expand F) src.symm
    _ = T (rho (sB x)) := (LinearMap.congr_fun hR (sB x)).symm
    _ = T (tB (rho x)) := congrArg T (LinearMap.congr_fun external_chain x)
    _ = insertionBar D.g (-D.raw) (T (rho x)) := LinearMap.congr_fun hT (rho x)
    _ = _ := congrArg (insertionBar D.g (-D.raw)) endR

#print axioms originalPositiveWords_leftInverse21
#print axioms actualWords_rebuild_positive21
#print axioms actualCOS_dg_of_positiveGeneratorReads21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end