import HigherReconstruction.DiagonalMoritaTransport
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}

/-- A graded algebraic table has associative composition for each
choice of arithmetic witnesses, including intermediate off-diagonal indices. -/
theorem reassoc (L : Table.{u,v,w} k S) (e : i+j=n) (d : n+q=t) (e' : j+q=l) (d' : i+l=t)
    (x : (L.hom W Z).X i) (y : (L.hom V W).X j) (z : (L.hom U V).X q) :
    L.m d (L.m e x y) z = L.m d' x (L.m e' y z) := by
  subst l
  exact L.assoc e d _ _ _

theorem reassocH (L : Table.{u,v,w} k S) (e : i+j=n) (d : n+q=t) (e' : j+q=l) (d' : i+l=t)
    (x : L.Hom W Z i) (y : L.Hom V W j) (z : L.Hom U V q) :
    L.comp d (L.comp e x y) z = L.comp d' x (L.comp e' y z) := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  obtain ⟨z,rfl⟩ := (exacts _ _).mkQ_surjective z
  rw [comp_cls,comp_cls,comp_cls,comp_cls]
  exact congrArg (cls (L.hom U Z) t) (Subtype.ext (L.reassoc e d e' d' _ _ _))

theorem unitH (x : L.Hom U V i) :
    L.comp (zero_add i) (L.ident V) x = x ∧ L.comp (add_zero i) x (L.ident U) = x := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  rw [ident,ident,comp_cls,comp_cls]
  exact ⟨congrArg (cls (L.hom U V) _) (Subtype.ext (L.unit x.val).1),
    congrArg (cls (L.hom U V) _) (Subtype.ext (L.unit x.val).2)⟩

theorem quasi_of_bij {D E : Cochain.{u,v} k} (g : Chain D E)
    (h : ∀ n, Function.Bijective (onH g n)) : Quasi g where
  lift n y hy := by
    let z : cycles E (n+1) := ⟨y,hy⟩
    obtain ⟨x,hx⟩ := (h _).surjective (cls E (n+1) z)
    obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
    rw [onH_cls] at hx
    obtain ⟨w,hw⟩ := (boundary_at _).mp ((cls_eq _ _).mp hx.symm)
    exact ⟨x.val,x.property,w,by change E.d n w = y - g.app _ x.val at hw; rw [hw,add_sub_cancel]⟩
  detect n x hx := by
    rintro ⟨w,hw⟩
    let z : cycles D (n+1) := ⟨x,hx⟩
    have eq : cls D (n+1) z = 0 := by
      apply (h _).injective
      rw [onH_cls,map_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((boundary_at _).mpr ⟨w,hw⟩)
    have hz : z ∈ exacts D (n+1) := (Submodule.Quotient.mk_eq_zero _).mp eq
    exact (boundary_at _).mp hz

#print axioms reassocH
#print axioms unitH
#print axioms quasi_of_bij
end Table
end HigherReconstruction.PointRecovery.Morita
end
