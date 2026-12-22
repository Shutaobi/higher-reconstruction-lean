import HigherReconstruction.HHBCKCategory

/-! k-linear model of the honest homotopy relation on closed maps. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open CategoryTheory
universe u
variable {k A R Q : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] {M : Model k A R} {P : DGSide M Q}
  {V W X Y : Obj P}

def zeroClosed {X Z : Obj P} : Closed X Z :=
  ⟨0,⟨fun _ _ => by simp,fun _ _ _ => Submodule.zero_mem _⟩,fun _ => by simp⟩

def closedSpace (X Y : Obj P) : Submodule k (X.V →ₗ[k] Y.V) where
  carrier := {f | X.dg.GrMap Y.dg 0 f ∧ ∀ x, Y.dg.δ (f x) = f (X.dg.δ x)}
  zero_mem' := ⟨⟨fun _ _ => by simp,fun _ _ _ => by simp⟩,fun _ => by simp⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨⟨fun x q => ?_,fun i z hz => Submodule.add_mem _ (hf.1.2 i z hz) (hg.1.2 i z hz)⟩,
      fun x => ?_⟩
    · simp only [LinearMap.add_apply,hf.1.1,hg.1.1,map_add]
    · simp only [LinearMap.add_apply,map_add,hf.2,hg.2]
  smul_mem' := by
    intro c f hf
    refine ⟨⟨fun x q => ?_,fun i z hz => Submodule.smul_mem _ c (hf.1.2 i z hz)⟩,fun x => ?_⟩
    · simp only [LinearMap.smul_apply,hf.1.1,map_smul]
    · simp only [LinearMap.smul_apply,map_smul,hf.2]

def Closed.vector (f : Closed X Y) : closedSpace X Y := ⟨f.f,f.graded,f.chain⟩
def Closed.ofVector (f : closedSpace X Y) : Closed X Y := ⟨f.val,f.property.1,f.property.2⟩

def nullSpace (X Y : Obj P) : Submodule k (closedSpace X Y) where
  carrier := {f | Closed.Homotopic (Closed.ofVector f) zeroClosed}
  zero_mem' := Closed.hom_refl zeroClosed
  add_mem' := by
    rintro f g ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    refine ⟨a+b,⟨fun x q => by simp [ha.1 x q,hb.1 x q],
      fun i x hx => Submodule.add_mem _ (ha.2 i x hx) (hb.2 i x hx)⟩,fun x => ?_⟩
    specialize ea x
    change f.val x - 0 = _ at ea
    specialize eb x
    change g.val x - 0 = _ at eb
    change f.val x + g.val x - 0 = _
    simp only [sub_zero] at ea eb ⊢
    simp only [LinearMap.add_apply,map_add,ea,eb]
    abel
  smul_mem' := by
    rintro c f ⟨a,ha,ea⟩
    refine ⟨c • a,⟨fun x q => by simp [ha.1 x q],
      fun i x hx => Submodule.smul_mem _ c (ha.2 i x hx)⟩,fun x => ?_⟩
    specialize ea x
    change f.val x - 0 = _ at ea
    change c • f.val x - 0 = _
    simp only [sub_zero] at ea ⊢
    simp only [LinearMap.smul_apply,map_smul,ea,smul_add]

theorem quotient_rel (f g : Closed X Y) :
    Closed.Homotopic f g ↔ f.vector-g.vector ∈ nullSpace X Y := by
  change _ ↔ Closed.Homotopic (Closed.ofVector (f.vector-g.vector)) zeroClosed
  constructor <;> rintro ⟨h,hh,e⟩ <;> exact ⟨h,hh,fun x => by simpa [Closed.ofVector,Closed.vector,zeroClosed] using e x⟩

def nativeHom (X Y : Obj P) : (X ⟶ Y) ≃ ((closedSpace X Y) ⧸ nullSpace X Y) where
  toFun f := Quotient.liftOn f (fun g => (nullSpace X Y).mkQ g.vector)
    (fun f g h => (Submodule.Quotient.eq _).mpr ((quotient_rel f g).mp h))
  invFun f := Quotient.liftOn f (fun g => asClass (Closed.ofVector g))
    (fun f g h => (class_eq_iff _ _).mpr ((quotient_rel _ _).mpr
      ((Submodule.quotientRel_def _).mp h)))
  left_inv := by
    intro f
    induction f using Quotient.inductionOn with
    | _ f => exact congrArg asClass (Closed.ext rfl)
  right_inv := by
    intro f
    induction f using Quotient.inductionOn with
    | _ f => exact congrArg (nullSpace X Y).mkQ (Subtype.ext rfl)

theorem nativeHom_mk (f : Closed X Y) :
    nativeHom X Y (asClass f) = (nullSpace X Y).mkQ f.vector := rfl

#print axioms quotient_rel
#print axioms nativeHom_mk
end HigherReconstruction.HHBarMap.LiteralK
end
