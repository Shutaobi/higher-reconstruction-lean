import HigherReconstruction.KOCone

/-! §3.2: mixed cohomology is finite in each degree.
Only the covariant variable is needed, by using both generators. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalTower DiagonalEnriched DiagonalClasses
universe u v w
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S} {X Y Z W : S}
variable {i j n : ℤ}

def byPost (W : S) (e : i+j=n) (a : L.Hom X Y i) :
    L.Hom W X j →ₗ[k] L.Hom W Y n where
  toFun b := L.comp e a b
  map_add' b c := by
    obtain ⟨a,rfl⟩ := (exacts _ _).mkQ_surjective a
    obtain ⟨b,rfl⟩ := (exacts _ _).mkQ_surjective b
    obtain ⟨c,rfl⟩ := (exacts _ _).mkQ_surjective c
    rw [← map_add,comp_cls,comp_cls,comp_cls,← map_add]
    exact congrArg (cls (L.hom W Y) _) (Subtype.ext (map_add (L.m e a.val) b.val c.val))
  map_smul' r b := by
    obtain ⟨a,rfl⟩ := (exacts _ _).mkQ_surjective a
    obtain ⟨b,rfl⟩ := (exacts _ _).mkQ_surjective b
    rw [RingHom.id_apply,← map_smul,comp_cls,comp_cls,← map_smul]
    exact congrArg (cls (L.hom W Y) _) (Subtype.ext (map_smul (L.m e a.val) r b.val))

/-- The graded split permits a nonzero shift on the two maps. -/
theorem GrSplit.finite_target (e : L.GrSplit X Y i)
    (h : ∀ j, FiniteDimensional k (L.Hom W Y j)) (j : ℤ) :
    FiniteDimensional k (L.Hom W X j) := by
  obtain ⟨a,b,hba⟩ := e
  haveI := h (i+j)
  apply Module.Finite.of_surjective (byPost W (show -i + (i+j) = j by omega) b)
  intro x
  refine ⟨L.comp rfl a x,?_⟩
  change L.comp (show -i + (i+j) = j by omega) b (L.comp rfl a x) = x
  rw [← L.reassocH (neg_add_cancel i) (zero_add j) rfl (show -i+(i+j)=j by omega) b a x,hba]
  exact (unitH x).1

theorem Hull.finite_target (h : L.Hull X Y)
    (hX : ∀ j, FiniteDimensional k (L.Hom W X j)) (j : ℤ) :
    FiniteDimensional k (L.Hom W Y j) := by
  induction h generalizing j with
  | base => exact hX j
  | summand e _ ih => exact e.finite_target ih j
  | @cone A B C e _ _ ih bh =>
    obtain ⟨c,hc⟩ := e
    haveI := FiniteCone.finite (post W c.f) j (bh j) (ih (j+1))
    exact Module.Finite.of_surjective (onH (c.check W) j) (onH_bij _ (hc W) j).surjective

/-- In particular all finite cells labelled by actual graded shifts of the two
objects have finite homogeneous coordinates, with no telescope model. -/
theorem GrSplit.finite_source (e : L.GrSplit X Y i)
    (h : ∀ j, FiniteDimensional k (L.Hom Y W j)) (j : ℤ) :
    FiniteDimensional k (L.Hom X W j) := by
  obtain ⟨a,b,hba⟩ := e
  let f : L.Hom Y W (j+ -i) →ₗ[k] L.Hom X W j :=
    { toFun := fun y => L.comp (show j+ -i+i=j by omega) y a
      map_add' := by
        intro y z
        obtain ⟨a,rfl⟩ := (exacts _ _).mkQ_surjective a
        obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
        obtain ⟨z,rfl⟩ := (exacts _ _).mkQ_surjective z
        rw [← map_add,comp_cls,comp_cls,comp_cls,← map_add]
        apply congrArg (cls (L.hom X W) _)
        apply Subtype.ext
        change L.m (show j+ -i+i=j by omega) (y.val + z.val) a.val = L.m (show j+ -i+i=j by omega) y.val a.val + L.m (show j+ -i+i=j by omega) z.val a.val
        rw [map_add,LinearMap.add_apply]
      map_smul' := by
        intro r y
        obtain ⟨a,rfl⟩ := (exacts _ _).mkQ_surjective a
        obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
        rw [RingHom.id_apply,← map_smul,comp_cls,comp_cls,← map_smul]
        apply congrArg (cls (L.hom X W) _)
        apply Subtype.ext
        change L.m (show j+ -i+i=j by omega) (r • y.val) a.val = r • L.m (show j+ -i+i=j by omega) y.val a.val
        rw [map_smul,LinearMap.smul_apply] }
  haveI := h (j+ -i)
  apply Module.Finite.of_surjective f
  intro x
  refine ⟨L.comp rfl x b,?_⟩
  change L.comp (show j+ -i+i=j by omega) (L.comp rfl x b) a = x
  rw [L.reassocH rfl (show j+ -i+i=j by omega) (neg_add_cancel i) (add_zero j) x b a,hba]
  exact (unitH x).2

#print axioms byPost
#print axioms GrSplit.finite_target
#print axioms Hull.finite_target
#print axioms GrSplit.finite_source
end HigherReconstruction.PointRecovery.Morita.Table
end
