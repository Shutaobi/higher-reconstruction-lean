import HigherReconstruction.HHBCAnchorInverse
import HigherReconstruction.HHCOSPath
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor
open BarTriangular BarCoderivation HHBarMap COS
universe u
variable {k : Type u} [Field k]
abbrev Live (k : Type u) [Field k] := { X : AlgebraDG k // Nontrivial (H X 0) }
def alongLive (X : Live k) {Y : AlgebraDG k} (p : Zigzag X.val Y) : Live k :=
  ⟨Y, by
    obtain ⟨a,b,h⟩ := X.property
    exact ⟨⟨p.equiv 0 a, p.equiv 0 b, fun ee => h ((p.equiv 0).injective ee)⟩⟩⟩

structure Frame (X : Live k) where
  I : Type u
  unit : I
  wt : I → ℤ
  d : Module.End k (Words k I)
  mark : Letters k I ≃ₗ[k] (Π₀ i : ℤ, H X.val i)

variable {X Y Z : Live k} (F : ∀ X : Live k, Frame X)
def transport (p : Zigzag X.val Y.val) : Letters k (F X).I ≃ₗ[k] Letters k (F Y).I :=
  (F X).mark.trans ((DFinsupp.mapRange.linearEquiv fun i => p.equiv i).trans (F Y).mark.symm)

structure Move {X Y : Live k} (e : Letters k (F X).I ≃ₗ[k] Letters k (F Y).I) where
  f : List (F X).I → Letters k (F Y).I
  st : Strict (F X).unit (F Y).unit f
  bar : (expand f).comp (F X).d = (F Y).d.comp (expand f)
  grade : ∀ i, (project (F Y).wt i).comp (expand f) = (expand f).comp (project (F X).wt i)
  unary_eq : unary f = e.toLinearMap

namespace Move
variable {F} {e : Letters k (F X).I ≃ₗ[k] Letters k (F Y).I}
  {j : Letters k (F Y).I ≃ₗ[k] Letters k (F Z).I}

def next (p : Move F e) (q : Move F j) : Move F (e.trans j) where
  f := through p.f q.f
  st := strict p.f q.f p.st q.st
  bar := chain p.f q.f _ _ _ p.bar q.bar
  grade i := by rw [Anchor.bar,← LinearMap.comp_assoc,q.grade,LinearMap.comp_assoc,p.grade,LinearMap.comp_assoc]
  unary_eq := by rw [first,p.unary_eq,q.unary_eq]; rfl

def inv (p : Move F e) : Move F e.symm where
  f := backTerms p.f e p.unary_eq
  st := back_strict p.f e p.unary_eq p.st
  bar := by
    rw [back_bar]
    apply LinearMap.ext
    intro y
    exact (inverse_commutes p.f e _ (F X).d (F Y).d p.bar.symm y).symm
  grade i := by
    rw [back_bar]
    apply LinearMap.ext
    intro y
    let inv := back p.f e p.unary_eq
    apply inv.injective
    change inv (project (F X).wt i (inv.symm y)) = inv (inv.symm (project (F Y).wt i y))
    rw [inv.apply_symm_apply]
    have q := LinearMap.congr_fun (p.grade i) (inv.symm y)
    change project (F Y).wt i (inv (inv.symm y)) = inv (project (F X).wt i (inv.symm y)) at q
    rw [inv.apply_symm_apply] at q
    exact q.symm
  unary_eq := back_first p.f e p.unary_eq

def ident (X : Live k) : Move F (LinearEquiv.refl k (Letters k (F X).I)) where
  f := extract LinearMap.id
  st := by
    constructor
    · exact corestrict_word [(F X).unit]
    · intro w _ h
      change corestrict (word w) = 0
      rw [corestrict_word]
      split <;> simp_all
  bar := by
    have e : expand (extract (LinearMap.id : Module.End k (Words k (F X).I))) = LinearMap.id := by
      apply expand_extract
      · rfl
      · rw [TensorProduct.map_id,LinearMap.id_comp,LinearMap.comp_id]
    rw [e,LinearMap.id_comp,LinearMap.comp_id]
  grade i := by
    have e : expand (extract (LinearMap.id : Module.End k (Words k (F X).I))) = LinearMap.id := by
      apply expand_extract
      · rfl
      · rw [TensorProduct.map_id,LinearMap.id_comp,LinearMap.comp_id]
    rw [e,LinearMap.id_comp,LinearMap.comp_id]
  unary_eq := by
    apply Finsupp.lhom_ext
    intro i r
    rw [show Finsupp.single i r = r • Finsupp.single i (1:k) by simp,map_smul,map_smul]
    congr 1
    exact (unary_single _ _).trans (corestrict_word _)
end Move

theorem transport_nil (X : Live k) :
    transport F (X:=X) (Y:=X) (Zigzag.nil X.val) = LinearEquiv.refl k (Letters k (F X).I) := by
  simp [transport, Zigzag.equiv_nil]

theorem transport_fwd (p : Zigzag X.val Y.val) (e : Edge Y.val Z.val) :
    transport F (X:=X) (Y:=Z) (p.fwd e) = (transport F (X:=X) (Y:=Y) p).trans (transport F (X:=Y) (Y:=Z) ((Zigzag.nil Y.val).fwd e)) := by
  apply LinearEquiv.ext
  intro a
  simp [transport,Zigzag.equiv_fwd,Zigzag.equiv_nil,DFinsupp.mapRange.linearEquiv_trans]

theorem transport_bwd (p : Zigzag X.val Y.val) (e : Edge Z.val Y.val) :
    transport F (X:=X) (Y:=Z) (p.bwd e) = (transport F (X:=X) (Y:=Y) p).trans (transport F (X:=Z) (Y:=Y) ((Zigzag.nil Z.val).fwd e)).symm := by
  apply LinearEquiv.ext
  intro a
  simp [transport,Zigzag.equiv_bwd,Zigzag.equiv_fwd,Zigzag.equiv_nil,
    DFinsupp.mapRange.linearEquiv_trans, LinearEquiv.trans_symm]

/-- The prescribed transfer data are needed only on the selected path.
In particular, backward dg arrows need no inverse as strict dg arrows. -/
inductive Transfers : {X Y : Live k} → Zigzag X.val Y.val → Type (u+1)
  | nil (X : Live k) : Transfers (X:=X) (Y:=X) (Zigzag.nil X.val)
  | fwd {X Y Z} {p : Zigzag X.val Y.val} (e : Edge Y.val Z.val) :
      Transfers (X:=X) (Y:=Y) p → Move F (transport F (X:=Y) (Y:=Z) ((Zigzag.nil Y.val).fwd e)) → Transfers (X:=X) (Y:=Z) (p.fwd e)
  | bwd {X Y Z} {p : Zigzag X.val Y.val} (e : Edge Z.val Y.val) :
      Transfers (X:=X) (Y:=Y) p → Move F (transport F (X:=Z) (Y:=Y) ((Zigzag.nil Z.val).fwd e)) → Transfers (X:=X) (Y:=Z) (p.bwd e)

def traverse {p : Zigzag X.val Y.val} (t : Transfers F (X:=X) (Y:=Y) p) : Move F (transport F (X:=X) (Y:=Y) p) := by
  induction t with
  | nil => rw [transport_nil]; exact Move.ident _
  | fwd e t q p => rw [transport_fwd]; exact p.next q
  | bwd e t q p => rw [transport_bwd]; exact p.next q.inv

#print axioms traverse
end HigherReconstruction.HHPrimitive.Anchor
end
