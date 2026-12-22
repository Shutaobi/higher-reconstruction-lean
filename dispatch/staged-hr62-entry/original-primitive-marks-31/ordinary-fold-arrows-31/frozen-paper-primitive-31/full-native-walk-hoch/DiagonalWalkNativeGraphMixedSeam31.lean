import HigherReconstruction.DiagonalGraphTable
import HigherReconstruction.DiagonalWalkLow
import HigherReconstruction.DiagonalWalkRawDiff31

/-! The literal mixed seam differential on independently selected
degree-zero families, without assuming they commute. This is the
same off-diagonal action appearing in the triangular graph cylinder. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable {x y z d : S} {p n : ℤ}
set_option maxHeartbeats 1320000
set_option synthInstance.maxHeartbeats 148000

def nativeWalkArityZero31 (u : ∀ x, (L.hom x x).X 0) : TermsAt L 0 := fun {x _ n} w h =>
  Walk.rec (motive:=fun y w => w.deg+0=n → (L.hom x y).X n)
    (fun e => (show (0:ℤ)=n from e) ▸ u x)
    (fun _ _ _ _ => 0) w h

theorem nativeWalkArityZero_head31 (u : ∀ x, (L.hom x x).X 0) (x : S) :
    head (nativeWalkArityZero31 u) x=u x := rfl

theorem nativeWalkArityZero_cons31 (u : ∀ x, (L.hom x x).X 0) (a : (L.hom y z).X p)
    (v : Walk L x y) (h : (cons a v).deg+0=n) :
    nativeWalkArityZero31 u (cons a v) h=0 := rfl

theorem nativeWalkArityZero_linear31 (u : ∀ x, (L.hom x x).X 0) :
    Multilinear (nativeWalkArityZero31 u) := by
  intro x y z d p n v w h
  exact ⟨0,fun a => by cases v <;> rfl⟩

variable (F : L.Embedding M)
local notation "B" => (Table.Graph.glue F)

def nativeGraphBlockHead31 (A : ∀ a, (L.hom a a).X 0) (C : ∀ b, (M.hom b b).X 0) :
    ∀ x, (B.hom x x).X 0
  | .inl a => A a
  | .inr b => C b

theorem nativeGraphBlockHead_rhsSeam31 (A : ∀ a, (L.hom a a).X 0) (C : ∀ b, (M.hom b b).X 0)
    (a : S) (b : T) (s : (M.hom b (F.obj a)).X 0) :
    rhs (nativeWalkArityZero31 (nativeGraphBlockHead31 F A C)) (cons (L:=B) s (.nil (.inr b))) rfl =
      M.m (add_zero 0) s (C b)-M.m (zero_add 0) (F.push a a 0 (A a)) s := by
  rw [rhs_one,nativeWalkArityZero_cons31,sub_zero,nativeWalkArityZero_head31,nativeWalkArityZero_head31]
  rfl

theorem nativeGraphBlockHead_diffSeam31 (A : ∀ a, (L.hom a a).X 0) (C : ∀ b, (M.hom b b).X 0)
    (a : S) (b : T) (s : (M.hom b (F.obj a)).X 0) :
    rawCoeff31 (rawDiff31 B 0 (rawOfTerms31 (nativeWalkArityZero31 (nativeGraphBlockHead31 F A C))))
      (cons (L:=B) s (.nil (.inr b))) rfl =
        M.m (zero_add 0) (F.push a a 0 (A a)) s-M.m (add_zero 0) s (C b) := by
  let f := nativeWalkArityZero31 (nativeGraphBlockHead31 F A C)
  have E : @Eq (TermsAt B 0) (@rawCoeff31 k _ (S ⊕ T) B 0 (rawOfTerms31 f)) (@f) := rawCoeff_rawOfTerms31 f
  rw [rawDiff31_read (cons (L:=B) s (.nil (.inr b))) (n:=-1) rfl,E,
      nativeWalkArityZero_cons31,map_zero,nativeGraphBlockHead_rhsSeam31,zero_sub,neg_sub]

#print axioms nativeWalkArityZero_linear31
#print axioms nativeGraphBlockHead_rhsSeam31
#print axioms nativeGraphBlockHead_diffSeam31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
