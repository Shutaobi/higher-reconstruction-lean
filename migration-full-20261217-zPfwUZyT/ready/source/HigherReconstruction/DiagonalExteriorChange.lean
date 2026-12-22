import HigherReconstruction.DiagonalOptionFrame

/-!
# Exterior extension of scalars: explicit naturality on the homogeneous basis
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open CompletedDiagonalOperators ExteriorCoordinates ExteriorFiniteBasis DiagonalExterior
open scoped Classical
variable {R T I J : Type*} [CommRing R] [CommRing T] (φ : R →+* T)
abbrev Λ (R I : Type*) [CommRing R] := Ext R (I → R)

structure ExteriorChange (I : Type*) where
  hom : Λ R I →+* Λ T I
  scalars : ∀ r, hom (algebraMap R (Λ R I) r) = algebraMap T (Λ T I) (φ r)
  generators : ∀ x, hom (ExteriorAlgebra.ι R x) = ExteriorAlgebra.ι T (fun i => φ (x i))

def extension (I : Type*) : ExteriorChange φ I := by
  letI : Algebra R (Λ T I) := Algebra.compHom (Λ T I) φ
  let f : (I → R) →ₗ[R] Λ T I := {
    toFun x := ExteriorAlgebra.ι T (fun i => φ (x i))
    map_add' x y := by
      have h : (fun i => φ ((x+y) i)) = (fun i => φ (x i)) + (fun i => φ (y i)) :=
        funext fun i => map_add φ _ _
      rw [h,map_add]
    map_smul' r x := by
      have h : (fun i => φ ((r • x) i)) = φ r • (fun i => φ (x i)) :=
        funext fun i => map_mul φ _ _
      rw [h,map_smul]
      rfl }
  have hf (x) : f x * f x = 0 := ExteriorAlgebra.ι_sq_zero _
  exact ⟨(ExteriorAlgebra.lift R ⟨f,hf⟩).toRingHom,
      fun r => (ExteriorAlgebra.lift R ⟨f,hf⟩).commutes r,
      fun x => ExteriorAlgebra.lift_ι_apply _ _ _ x⟩

abbrev extChange (I : Type*) := (extension φ I).hom

theorem ext_scalar (r : R) :
    extChange φ I (algebraMap R (Λ R I) r) = algebraMap T (Λ T I) (φ r) :=
  (extension φ I).scalars r

theorem ext_smul (r : R) (x : Λ R I) :
    extChange φ I (r • x) = φ r • extChange φ I x := by
  rw [Algebra.smul_def,map_mul,ext_scalar,Algebra.smul_def]

theorem ext_generators (x : I → R) :
    extChange φ I (ExteriorAlgebra.ι R x) = ExteriorAlgebra.ι T (fun i => φ (x i)) :=
  (extension φ I).generators x

set_option synthInstance.maxHeartbeats 80000 in
theorem ext_map (A : (I → R) →ₗ[R] (J → R)) (B : (I → T) →ₗ[T] (J → T))
    (h : ∀ x, (fun j => φ (A x j)) = B (fun i => φ (x i))) (x : Λ R I) :
    extChange φ J (ExteriorAlgebra.map A x) = ExteriorAlgebra.map B (extChange φ I x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes,ext_scalar,ext_scalar,AlgHom.commutes]
  | add x y hx hy => simp only [map_add,hx,hy]
  | ι_mul x v hx =>
    change extChange φ J (ExteriorAlgebra.map A (ExteriorAlgebra.ι R v * x)) =
      ExteriorAlgebra.map B (extChange φ I (ExteriorAlgebra.ι R v * x))
    rw [map_mul,map_mul,ExteriorAlgebra.map_apply_ι,ext_generators,h,hx,map_mul,
      map_mul,ext_generators,ExteriorAlgebra.map_apply_ι]

theorem ext_fin (n : ℕ) (i : Idx n) :
    extChange φ (Fin n) (exteriorFinBasis R n i) = exteriorFinBasis T n i := by
  induction n with
  | zero => rw [expand_zero,expand_zero,map_one]
  | succ n ih =>
    have hp (x : Fin n → R) :
        (fun j => φ (insertFin R n x j)) = insertFin T n (fun j => φ (x j)) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · change φ (Fin.cons (α := fun _ : Fin (n+1) => R) 0 x 0) =
          Fin.cons (α := fun _ : Fin (n+1) => T) 0 (fun j => φ (x j)) 0
        rw [Fin.cons_zero,Fin.cons_zero,map_zero]
      · change φ (Fin.cons (α := fun _ : Fin (n+1) => R) 0 x i.succ) =
          Fin.cons (α := fun _ : Fin (n+1) => T) 0 (fun j => φ (x j)) i.succ
        rw [Fin.cons_succ,Fin.cons_succ]
    have ha : (fun j => φ (axisFin R n j)) = axisFin T n := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · change φ (Fin.cons (α := fun _ : Fin (n+1) => R) 1 0 0) =
          Fin.cons (α := fun _ : Fin (n+1) => T) 1 0 0
        rw [Fin.cons_zero,Fin.cons_zero,map_one]
      · change φ (Fin.cons (α := fun _ : Fin (n+1) => R) 1 0 i.succ) =
          Fin.cons (α := fun _ : Fin (n+1) => T) 1 0 i.succ
        rw [Fin.cons_succ,Fin.cons_succ,Pi.zero_apply,Pi.zero_apply,map_zero]
    rcases i with i|i
    · rw [expand_old,expand_old,ext_map φ _ _ hp,ih]
    · rw [expand_new,expand_new,map_mul,ext_generators,ha,ext_map φ _ _ hp,ih]

theorem ext_basis [Fintype I] (i : Leg I) :
    extChange φ I (exteriorPiBasis R I i) = exteriorPiBasis T I i := by
  let e := (Fintype.equivFin I).symm
  change extChange φ I (ExteriorAlgebra.map (piCongr R e).toLinearMap
      (exteriorFinBasis R _ i)) =
      ExteriorAlgebra.map (piCongr T e).toLinearMap (exteriorFinBasis T _ i)
  rw [ext_map φ _ (piCongr T e).toLinearMap (fun _ => rfl),ext_fin]

#print axioms extension
#print axioms ext_basis
end
end HigherReconstruction.DiagonalOrdinary
