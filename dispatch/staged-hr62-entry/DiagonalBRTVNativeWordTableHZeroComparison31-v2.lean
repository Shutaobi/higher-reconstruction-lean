import HigherReconstruction.DiagonalBRTVBoundedQuotientNativeWordTable31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatHZeroCategory31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! The standard H⁰ of the actual native Word dg table agrees with
the existing Word H⁰ category by the identity on cycle representatives. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh CategoryTheory PointRecovery PointRecovery.Morita
open DiagonalTower (Cochain)
open DiagonalClasses (cycles exacts H cls)
open DiagonalEnriched (boundaries boundary_at)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

private theorem nativeWordBoundaryAtGrade31 (D : Cochain.{u,u+1} k) {n q : ℤ}
    (e : n+1=q) (v : D.X q) :
    v ∈ boundaries D q ↔ ∃ a : D.X n, cast (congrArg D.X e) (D.d n a) = v := by
  cases e
  exact boundary_at (D:=D) (n:=n) v

private theorem nativeWordBoundaryValue31 {A B : BoundedCoh R} (a : Word k K A B (-1)) :
    (wordBoundaryInCycles0_31 k K A B a).val =
      cast (congrArg (nativeWordCochain31 k K A B).X (show (-1:ℤ)+1=0 by decide))
        ((nativeWordCochain31 k K A B).d (-1) a) := rfl

theorem nativeWordTable31_exacts (A B : BoundedCoh R) :
    (exacts (nativeWordCochain31 k K A B) 0 : Submodule k (wordCycles0_31 k K A B)) =
      wordBoundaries0_31 k K A B := by
  apply Submodule.ext
  intro x
  change x.val ∈ boundaries (nativeWordCochain31 k K A B) 0 ↔
    x ∈ LinearMap.range (wordBoundaryInCycles0_31 k K A B)
  have h := nativeWordBoundaryAtGrade31 k (nativeWordCochain31 k K A B)
    (show (-1:ℤ)+1=0 by decide) x.val
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := h.mp hx
    exact ⟨y,Subtype.ext ((nativeWordBoundaryValue31 k K y).trans hy)⟩
  · rintro ⟨y,hy⟩
    have he := congrArg (fun x : wordCycles0_31 k K A B => x.val) hy
    exact h.mpr ⟨y,(nativeWordBoundaryValue31 k K y).symm.trans he⟩

private def nativeWordStandardHZeroTo31 (A B : BoundedCoh R) :
    WordHZero31 k K A B →ₗ[k] H (nativeWordCochain31 k K A B) 0 :=
  (wordBoundaries0_31 k K A B).liftQ (R₂:=k) (M₂:=H (nativeWordCochain31 k K A B) 0)
    (τ₁₂:=RingHom.id k) (cls (nativeWordCochain31 k K A B) 0) (by
      intro x hx
      apply LinearMap.mem_ker.mpr
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      rw [nativeWordTable31_exacts k K A B]
      exact hx)

private def nativeWordStandardHZeroFrom31 (A B : BoundedCoh R) :
    H (nativeWordCochain31 k K A B) 0 →ₗ[k] WordHZero31 k K A B :=
  (exacts (nativeWordCochain31 k K A B) 0).liftQ (R₂:=k) (M₂:=WordHZero31 k K A B)
    (τ₁₂:=RingHom.id k) (wordHZeroClass31 k K A B) (by
      intro x hx
      apply LinearMap.mem_ker.mpr
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      rw [← nativeWordTable31_exacts k K A B]
      exact hx)

def nativeWordStandardHZeroEquiv31 (A B : BoundedCoh R) :
    WordHZero31 k K A B ≃ₗ[k] H (nativeWordCochain31 k K A B) 0 where
  toFun := nativeWordStandardHZeroTo31 k K A B
  invFun := nativeWordStandardHZeroFrom31 k K A B
  left_inv x := by
    obtain ⟨z,rfl⟩ := (wordBoundaries0_31 k K A B).mkQ_surjective x
    rfl
  right_inv x := by
    obtain ⟨z,rfl⟩ := (exacts (nativeWordCochain31 k K A B) 0).mkQ_surjective x
    rfl
  map_add' := map_add (nativeWordStandardHZeroTo31 k K A B)
  map_smul' := map_smul (nativeWordStandardHZeroTo31 k K A B)

theorem nativeWordStandardHZeroEquiv31_class (x : wordCycles0_31 k K A B) :
    nativeWordStandardHZeroEquiv31 k K A B (wordHZeroClass31 k K A B x) =
      cls (nativeWordCochain31 k K A B) 0 x := rfl

theorem nativeWordTable31_zcomp0 (y : wordCycles0_31 k K B C) (x : wordCycles0_31 k K A B) :
    (nativeWordTable31 k K).zcomp (zero_add (0:ℤ)) y x =
      wordCycleComp0_31 k K A B C y x := by
  apply Subtype.ext
  change nativeWordTableM31 k K (zero_add (0:ℤ)) y.val x.val = wordComp0_31 k K A B C y.val x.val
  rw [nativeWordTableM31_apply]
  rfl

theorem nativeWordStandardHZeroEquiv31_comp (y : WordHZero31 k K B C) (x : WordHZero31 k K A B) :
    nativeWordStandardHZeroEquiv31 k K A C (wordHZeroComp31 k K A B C y x) =
      (nativeWordTable31 k K).comp (zero_add (0:ℤ))
        (nativeWordStandardHZeroEquiv31 k K B C y) (nativeWordStandardHZeroEquiv31 k K A B x) := by
  obtain ⟨y,rfl⟩ := (wordBoundaries0_31 k K B C).mkQ_surjective y
  obtain ⟨x,rfl⟩ := (wordBoundaries0_31 k K A B).mkQ_surjective x
  change nativeWordStandardHZeroEquiv31 k K A C
      (wordHZeroComp31 k K A B C (wordHZeroClass31 k K B C y) (wordHZeroClass31 k K A B x)) =
    (nativeWordTable31 k K).comp (zero_add (0:ℤ))
      (nativeWordStandardHZeroEquiv31 k K B C (wordHZeroClass31 k K B C y))
      (nativeWordStandardHZeroEquiv31 k K A B (wordHZeroClass31 k K A B x))
  simp only [wordHZeroComp31_class, nativeWordStandardHZeroEquiv31_class]
  let T := nativeWordTable31 k K
  let Y : T.ZMap B C 0 := y
  let X : T.ZMap A B 0 := x
  exact (congrArg (cls (T.hom A C) 0) (nativeWordTable31_zcomp0 k K y x).symm).trans
    (Table.comp_cls (L:=T) (zero_add (0:ℤ)) Y X).symm

def nativeWordStandardHZeroFunctor31 :
    WordHZeroObj31 k K ⥤ Table.OriginalHZeroObj31 (nativeWordTable31 k K) where
  obj A := ⟨A.model⟩
  map {A B} f := nativeWordStandardHZeroEquiv31 k K A.model B.model f
  map_id _ := rfl
  map_comp {A B C} f g := nativeWordStandardHZeroEquiv31_comp k K (A:=A.model) (B:=B.model) (C:=C.model) g f

#print axioms nativeWordTable31_exacts
#print axioms nativeWordStandardHZeroEquiv31
#print axioms nativeWordStandardHZeroEquiv31_comp
#print axioms nativeWordStandardHZeroFunctor31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
