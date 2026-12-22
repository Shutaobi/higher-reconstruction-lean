import HigherReconstruction.DiagonalBRTVBoundedQuotientTableHomLift31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! The same table after Hom-universe lift gives exactly the same H⁰
classes and ordinary composition. This forgets the ULift wrapper on the
original marked generator; it does not choose a comparison functor. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory DiagonalTower
open DiagonalClasses (exacts cls)
open DiagonalEnriched (boundaries boundary_at)
universe u v w
variable {k : Type u} [Field k] {O : Type w}
variable (T : Table.{u,v,w} k O)

private def upCycle0 (A B : O) : T.ZMap A B 0 →ₗ[k] (liftTable T).ZMap A B 0 where
  toFun x := ⟨ULift.up x.val,congrArg ULift.up x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def downCycle0 (A B : O) : (liftTable T).ZMap A B 0 →ₗ[k] T.ZMap A B 0 where
  toFun x := ⟨x.val.down,congrArg ULift.down x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem upCycle0_exact (A B : O) (x : T.ZMap A B 0)
    (hx : x ∈ exacts (T.hom A B) 0) : upCycle0 T A B x ∈ exacts ((liftTable T).hom A B) 0 := by
  have h : x.val ∈ boundaries (T.hom A B) ((-1:ℤ)+1) := hx
  obtain ⟨a,ha⟩ := (boundary_at (D:=T.hom A B) (n:=(-1:ℤ)) _).mp h
  have hh : (upCycle0 T A B x).val ∈ boundaries ((liftTable T).hom A B) ((-1:ℤ)+1) :=
    (boundary_at (D:=(liftTable T).hom A B) (n:=(-1:ℤ)) _).mpr
      ⟨ULift.up a,congrArg ULift.up ha⟩
  exact hh

private theorem downCycle0_exact (A B : O) (x : (liftTable T).ZMap A B 0)
    (hx : x ∈ exacts ((liftTable T).hom A B) 0) : downCycle0 T A B x ∈ exacts (T.hom A B) 0 := by
  have h : x.val ∈ boundaries ((liftTable T).hom A B) ((-1:ℤ)+1) := hx
  obtain ⟨a,ha⟩ := (boundary_at (D:=(liftTable T).hom A B) (n:=(-1:ℤ)) _).mp h
  have hh : (downCycle0 T A B x).val ∈ boundaries (T.hom A B) ((-1:ℤ)+1) :=
    (boundary_at (D:=T.hom A B) (n:=(-1:ℤ)) _).mpr
      ⟨a.down,congrArg ULift.down ha⟩
  exact hh

private def upHZero31 (A B : O) : T.Hom A B 0 →ₗ[k] (liftTable T).Hom A B 0 :=
  (exacts (T.hom A B) 0).liftQ (R₂:=k) (M₂:=(liftTable T).Hom A B 0) (τ₁₂:=RingHom.id k)
    ((cls ((liftTable T).hom A B) 0).comp (upCycle0 T A B)) (by
      intro x hx
      apply LinearMap.mem_ker.mpr
      exact (Submodule.Quotient.mk_eq_zero _).mpr (upCycle0_exact T A B x hx))

private def downHZero31 (A B : O) : (liftTable T).Hom A B 0 →ₗ[k] T.Hom A B 0 :=
  (exacts ((liftTable T).hom A B) 0).liftQ (R₂:=k) (M₂:=T.Hom A B 0) (τ₁₂:=RingHom.id k)
    ((cls (T.hom A B) 0).comp (downCycle0 T A B)) (by
      intro x hx
      apply LinearMap.mem_ker.mpr
      exact (Submodule.Quotient.mk_eq_zero _).mpr (downCycle0_exact T A B x hx))

def liftHZeroEquiv31 (A B : O) : T.Hom A B 0 ≃ₗ[k] (liftTable T).Hom A B 0 where
  toFun := upHZero31 T A B
  invFun := downHZero31 T A B
  left_inv z := by
    obtain ⟨x,rfl⟩ := (exacts (T.hom A B) 0).mkQ_surjective z
    rfl
  right_inv z := by
    obtain ⟨x,rfl⟩ := (exacts ((liftTable T).hom A B) 0).mkQ_surjective z
    rfl
  map_add' := map_add (upHZero31 T A B)
  map_smul' := map_smul (upHZero31 T A B)

theorem liftHZeroEquiv31_cls {A B : O} (x : T.ZMap A B 0) :
    liftHZeroEquiv31 T A B (cls (T.hom A B) 0 x) =
      cls ((liftTable T).hom A B) 0 (upCycle0 T A B x) := rfl

theorem liftHZeroEquiv31_symm_cls {A B : O} (x : (liftTable T).ZMap A B 0) :
    (liftHZeroEquiv31 T A B).symm (cls ((liftTable T).hom A B) 0 x) =
      cls (T.hom A B) 0 (downCycle0 T A B x) := rfl

theorem liftHZeroEquiv31_id (A : O) : liftHZeroEquiv31 T A A (T.ident A) = (liftTable T).ident A := rfl

theorem liftHZeroEquiv31_comp {A B C : O} (y : T.Hom B C 0) (x : T.Hom A B 0) :
    liftHZeroEquiv31 T A C (T.comp (zero_add (0:ℤ)) y x) =
      (liftTable T).comp (zero_add (0:ℤ)) (liftHZeroEquiv31 T B C y) (liftHZeroEquiv31 T A B x) := by
  obtain ⟨y,rfl⟩ := (exacts (T.hom B C) 0).mkQ_surjective y
  obtain ⟨x,rfl⟩ := (exacts (T.hom A B) 0).mkQ_surjective x
  rw [Table.comp_cls, liftHZeroEquiv31_cls,liftHZeroEquiv31_cls,liftHZeroEquiv31_cls,Table.comp_cls]
  rfl

def liftTableHZeroUp31 : Table.OriginalHZeroObj31 T ⥤ Table.OriginalHZeroObj31 (liftTable T) where
  obj A := ⟨A.val⟩
  map {A B} f := liftHZeroEquiv31 T A.val B.val f
  map_id A := liftHZeroEquiv31_id T A.val
  map_comp {A B C} f g := liftHZeroEquiv31_comp T (A:=A.val) (B:=B.val) (C:=C.val) g f

def liftTableHZeroDown31 : Table.OriginalHZeroObj31 (liftTable T) ⥤ Table.OriginalHZeroObj31 T where
  obj A := ⟨A.val⟩
  map {A B} f := (liftHZeroEquiv31 T A.val B.val).symm f
  map_id A := by
    apply (liftHZeroEquiv31 T A.val A.val).injective
    change liftHZeroEquiv31 T A.val A.val ((liftHZeroEquiv31 T A.val A.val).symm ((liftTable T).ident A.val)) =
      liftHZeroEquiv31 T A.val A.val (T.ident A.val)
    rw [LinearEquiv.apply_symm_apply, liftHZeroEquiv31_id]
  map_comp {A B C} f g := by
    apply (liftHZeroEquiv31 T A.val C.val).injective
    change liftHZeroEquiv31 T A.val C.val ((liftHZeroEquiv31 T A.val C.val).symm
      ((liftTable T).comp (zero_add (0:ℤ)) g f)) =
        liftHZeroEquiv31 T A.val C.val (T.comp (zero_add (0:ℤ))
          ((liftHZeroEquiv31 T B.val C.val).symm g) ((liftHZeroEquiv31 T A.val B.val).symm f))
    rw [LinearEquiv.apply_symm_apply, liftHZeroEquiv31_comp,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

#print axioms liftHZeroEquiv31
#print axioms liftHZeroEquiv31_comp
#print axioms liftTableHZeroUp31
#print axioms liftTableHZeroDown31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
