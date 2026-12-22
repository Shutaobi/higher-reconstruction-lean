import HigherReconstruction.DiagonalBRTVGraded

/-! Take closed representatives of the same graded retract classes and
one actual degree minus one boundary, using only the original table
operations. This constraint does not store an arbitrary Test. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (cls cls_eq cls_pick pick)
open DiagonalEnriched (boundary_at boundaries)
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)

structure FiniteClosedGradedRetract21 (X Y : S) (n : ℤ) where
  inc : L.ZMap X Y n
  proj : L.ZMap Y X (-n)
  homotopy : (L.hom X X).X (-1)
  equation : (L.hom X X).d (-1) homotopy =
    L.m (neg_add_cancel n) proj.val inc.val - L.id X

variable {X Y : S} {n : ℤ}

theorem finiteClosedGradedRetract_ofClasses21
    (i : L.Hom X Y n) (p : L.Hom Y X (-n))
    (e : L.comp (neg_add_cancel n) p i = L.ident X) :
    ∃ t : L.FiniteClosedGradedRetract21 X Y n,
      cls (L.hom X Y) n t.inc = i ∧ cls (L.hom Y X) (-n) t.proj = p := by
  let a := pick (L.hom X Y) n i
  let b := pick (L.hom Y X) (-n) p
  let unit : L.ZMap X X 0 := ⟨L.id X,L.closed X⟩
  have ha : cls (L.hom X Y) n a = i := cls_pick i
  have hb : cls (L.hom Y X) (-n) b = p := cls_pick p
  have hcls : cls (L.hom X X) 0 (L.zcomp (neg_add_cancel n) b a) =
      cls (L.hom X X) 0 unit := by
    rw [← L.comp_cls,ha,hb]
    exact e
  have hbd : (L.zcomp (neg_add_cancel n) b a).val - unit.val ∈
      boundaries (L.hom X X) 0 := (cls_eq _ _).mp hcls
  obtain ⟨h,hh⟩ := (boundary_at (D:=L.hom X X) (n:=(-1:ℤ))
    ((L.zcomp (neg_add_cancel n) b a).val - unit.val)).mp hbd
  exact ⟨⟨a,b,h,hh⟩,ha,hb⟩

theorem finiteClosedGradedRetract_grSplit21 (t : L.FiniteClosedGradedRetract21 X Y n) :
    L.GrSplit X Y n := by
  let unit : L.ZMap X X 0 := ⟨L.id X,L.closed X⟩
  have hbd : (L.zcomp (neg_add_cancel n) t.proj t.inc).val - unit.val ∈
      boundaries (L.hom X X) 0 :=
    (boundary_at (D:=L.hom X X) (n:=(-1:ℤ)) _).mpr ⟨t.homotopy,t.equation⟩
  have hcls : cls (L.hom X X) 0 (L.zcomp (neg_add_cancel n) t.proj t.inc) =
      cls (L.hom X X) 0 unit := (cls_eq _ _).mpr hbd
  exact ⟨cls (L.hom X Y) n t.inc, cls (L.hom Y X) (-n) t.proj,
    (L.comp_cls (neg_add_cancel n) t.proj t.inc).trans hcls⟩

#print axioms FiniteClosedGradedRetract21
#print axioms finiteClosedGradedRetract_ofClasses21
#print axioms finiteClosedGradedRetract_grSplit21
end HigherReconstruction.PointRecovery.Morita.Table
end
