import HigherReconstruction.D5GeoCBKFreePresentation

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Simples.CBKCompare
open scoped TensorProduct
open TensorProduct LinearMap
universe u
variable {F B S T : Type u} [Field F] [Ring B] [Algebra F B]
  [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]
  [AddCommGroup T] [Module F T] [Module B T] [IsScalarTower F B T]

abbrev RelHom := Relations (F:=F) (B:=B) (S:=S) →ₗ[B] T

def backRel (h : RelHom (F:=F) (B:=B) (S:=S) (T:=T)) : mixedZ F B S T :=
  ⟨LinearMap.mk₂ F (fun b x => h (letter (F:=F) b x))
    (fun a b x => by simp [letter,add_tmul])
    (fun r b x => by simp [letter,smul_tmul])
    (fun b x y => by simp [letter,tmul_add])
    (fun r b x => by simp [letter,tmul_smul]),
  fun a b x => by
    change h (letter (F:=F) (a*b) x) =
      a • h (letter (F:=F) b x) + h (letter (F:=F) a (b • x))
    rw [letter_mul,map_add,map_smul]⟩

def backLinear : RelHom (F:=F) (B:=B) (S:=S) (T:=T) →ₗ[F] mixedZ F B S T where
  toFun := backRel
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem back_read (d : mixedZ F B S T) : backRel (readRel d) = d := by
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  exact read_letter d a

theorem read_back (h : RelHom (F:=F) (B:=B) (S:=S) (T:=T)) : readRel (backRel h) = h := by
  have e : readDerivation (backRel h) = (h.restrictScalars F).comp retractRel := by
    apply TensorProduct.ext'
    intro a x
    rfl
  apply LinearMap.ext
  intro z
  change readDerivation (backRel h) z.val = h z
  rw [e]
  change h (retractRel z.val) = h z
  rw [retractRes]

def relationEquiv : RelHom (F:=F) (B:=B) (S:=S) (T:=T) ≃ₗ[F] mixedZ F B S T :=
  LinearEquiv.ofBijective backLinear
    ⟨fun x y e => (read_back x).symm.trans ((congrArg readRel e).trans (read_back y)),
      fun z => ⟨readRel z,back_read z⟩⟩

abbrev FreeHom := (B ⊗[F] S) →ₗ[B] T

def restrictRel : FreeHom (F:=F) (B:=B) (S:=S) (T:=T) →ₗ[F]
    RelHom (F:=F) (B:=B) (S:=S) (T:=T) where
  toFun f := f.comp (Relations (F:=F) (B:=B) (S:=S)).subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extendUnit (j : S →ₗ[F] T) : FreeHom (F:=F) (B:=B) (S:=S) (T:=T) :=
  AlgebraTensorModule.lift (LinearMap.toSpanSingleton B (S →ₗ[F] T) j)

theorem back_restrict (f : FreeHom (F:=F) (B:=B) (S:=S) (T:=T)) :
    backRel (restrictRel f) = mixedD F B S T ((f.restrictScalars F).comp splitUnit) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro x
  change f ((letter (F:=F) a x).val) = a • f (1 ⊗ₜ[F] x) - f (1 ⊗ₜ[F] (a • x))
  rw [letter_val,map_sub,show a ⊗ₜ[F] x = a • ((1:B) ⊗ₜ[F] x) by
    change _ = (a*1) ⊗ₜ[F] x
    rw [mul_one],map_smul]

omit [Module B S] [IsScalarTower F B S] in
theorem extend_eval (j : S →ₗ[F] T) :
    ((extendUnit (B:=B) j).restrictScalars F).comp splitUnit = j := by
  apply LinearMap.ext
  intro x
  change (1:B) • j x = j x
  rw [one_smul]

theorem relation_range :
    (LinearMap.range (restrictRel (F:=F) (B:=B) (S:=S) (T:=T))).map relationEquiv.toLinearMap =
      mixedB F B S T := by
  ext z
  constructor
  · rintro ⟨x,⟨f,rfl⟩,rfl⟩
    exact ⟨(f.restrictScalars F).comp splitUnit, (back_restrict f).symm⟩
  · rintro ⟨j,rfl⟩
    refine ⟨restrictRel (extendUnit (B:=B) j),⟨_,rfl⟩,?_⟩
    change backRel (restrictRel (extendUnit (B:=B) j)) = _
    rw [back_restrict,extend_eval]

abbrev PresentedExt :=
  RelHom (F:=F) (B:=B) (S:=S) (T:=T) ⧸ LinearMap.range (restrictRel (F:=F) (B:=B) (S:=S) (T:=T))

def extPresentation :
    PresentedExt (F:=F) (B:=B) (S:=S) (T:=T) ≃ₗ[F] ExtST F B S T :=
  Submodule.Quotient.equiv _ _ relationEquiv relation_range

#print axioms extPresentation
end HigherReconstruction.D5Contact.Formal.Geometry.Simples.CBKCompare
