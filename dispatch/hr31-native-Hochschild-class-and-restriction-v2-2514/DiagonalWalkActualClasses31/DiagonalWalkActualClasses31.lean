import HigherReconstruction.DiagonalWalkActualCycles31

/-! The class quotient of the actual complete cochain complex has
exactly the original Walk coboundaries, including arity zero. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses DiagonalTower DiagonalEnriched
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,max u v,w} k S}
variable {r n : ℤ} {x y : S}
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 145000

def HomotopyAt31 (c d : Walk.Cycle L (r+1)) : Prop :=
  ∃ f : TermsAt L r, Multilinear f ∧
    ∀ {x y n} (a : Walk L x y) (h : a.deg+r=n),
      c.terms a (n:=n+1) (by omega) - d.terms a (n:=n+1) (by omega) =
        (L.hom x y).d n (f a h) - rhs f a (congrArg (·+1) h)

theorem actualWalkTerm31_sub_read (c d : Walk.Cycle L r)
    (a : Walk L x y) (h : a.deg+r=n) :
    rawCoeff31 ((actualWalkTerm31 c.terms c.linear).val -
      (actualWalkTerm31 d.terms d.linear).val) a h = c.terms a h - d.terms a h := by
  exact (map_sub (rawCoeffEval31 a h) _ _).trans
    (congrArg₂ (·-·) (actualWalkTerm31_eval c.terms c.linear a h)
      (actualWalkTerm31_eval d.terms d.linear a h))

theorem rawCoeffTransport31_injective (a : Walk L x y) (h : a.deg+r=n) :
    Function.Injective (fun z : (L.hom x y).X (a.deg+r) => (show (L.hom x y).X n from h ▸ z)) := by
  subst n
  exact Function.injective_id

theorem actualWalkClass31_eq_iff (c d : Walk.Cycle L (r+1)) :
    actualWalkClass31 c = actualWalkClass31 d ↔ HomotopyAt31 c d := by
  unfold actualWalkClass31
  rw [cls_eq,boundary_at]
  constructor
  · rintro ⟨f,hf⟩
    change multilinearDiff31 L r f = actualWalkTerm31 c.terms c.linear - actualWalkTerm31 d.terms d.linear at hf
    have h' : rawDiff31 L r f.val =
        (actualWalkTerm31 c.terms c.linear).val-(actualWalkTerm31 d.terms d.linear).val :=
      congrArg (fun x : multilinearTerms31 L (r+1) => x.val) hf
    refine ⟨rawCoeff31 f.val,f.property,?_⟩
    intro x y n a e
    have hr := rawDiff31_read a e f.val
    rw [h'] at hr
    have e₁ : a.deg+(r+1)=n+1 := by omega
    have hsub := actualWalkTerm31_sub_read.{u,v,w} (L:=L) (r:=r+1) c d a e₁
    exact hsub.symm.trans hr
  · rintro ⟨f,hf,h⟩
    refine ⟨actualWalkTerm31 f hf,?_⟩
    change multilinearDiff31 L r (actualWalkTerm31 f hf) =
      actualWalkTerm31 c.terms c.linear - actualWalkTerm31 d.terms d.linear
    apply Subtype.ext
    funext x y a
    have g : a.deg+(r+1)=a.deg+r+1 := by omega
    apply rawCoeffTransport31_injective a g
    change rawCoeff31 (rawDiff31 L r (actualWalkTerm31 f hf).val) a g =
      rawCoeff31 ((actualWalkTerm31 c.terms c.linear).val-(actualWalkTerm31 d.terms d.linear).val) a g
    have E : @Eq (TermsAt L r) (@rawCoeff31 k _ S L r (actualWalkTerm31 f hf).val) (@f) :=
      rawCoeff_rawOfTerms31 f
    calc
      _ = (L.hom x y).d (a.deg+r) (rawCoeff31 (actualWalkTerm31 f hf).val a rfl) -
          rhs (rawCoeff31 (actualWalkTerm31 f hf).val) a rfl :=
        rawDiff31_read a rfl (actualWalkTerm31 f hf).val
      _ = (L.hom x y).d (a.deg+r) (f a rfl) - rhs f a rfl :=
        congrArg₂ (·-·) (congrArg ((L.hom x y).d (a.deg+r)) (actualWalkTerm31_eval f hf a rfl))
          (congrArg (fun f : TermsAt L r => rhs f a rfl) E)
      _ = c.terms a g - d.terms a g := (h a rfl).symm
      _ = _ := (actualWalkTerm31_sub_read.{u,v,w} (L:=L) (r:=r+1) c d a g).symm

theorem actualWalkClass31_degreeZero (c d : Walk.Cycle L 0) :
    actualWalkClass31 c = actualWalkClass31 d ↔ Cohomologous c d :=
  actualWalkClass31_eq_iff (r:=-1) c d

#print axioms actualWalkTerm31_sub_read
#print axioms actualWalkClass31_eq_iff
#print axioms actualWalkClass31_degreeZero
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
