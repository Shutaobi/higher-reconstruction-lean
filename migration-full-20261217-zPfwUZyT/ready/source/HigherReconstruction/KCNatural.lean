import HigherReconstruction.KCCross

/-! The conjugation formula is forced by the mixed differential, in every integer degree. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG.Interval
open HHPrimitive.COS HHBarMap.DGSide BarCoderivation Enriched
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4300
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]
variable (B : DG k C) {X Y Z : O} {i j l : ℤ}

theorem characterized (e : C.Iso X Y 0) (a : C.W X X i) (b : C.W Y Y i) :
    C.mul a.val e.hom = C.mul e.hom b.val ↔ e.transport i a = b := by
  constructor
  · intro h
    apply Subtype.ext
    change C.mul (C.mul e.inv a.val) e.hom = b.val
    rw [C.assoc,h,← C.assoc,e.right,C.one_mul]
  · rintro rfl
    change _ = C.mul e.hom (C.mul (C.mul e.inv a.val) e.hom)
    rw [← C.assoc,← C.assoc,e.left,C.one_mul]

variable (f : B.chain.Cy X Y 0) (e : C.Iso X Y 0) (hf : read B f = e.hom)
include hf

theorem square_read (i : ℤ) (w : H (span B f) i) :
    e.transport i (B.cohom X X i ((src B f).onH i w)) =
      B.cohom Y Y i ((tgt B f).onH i w) := by
  obtain ⟨t,rfl⟩ := (At.boundaries (span B f).W (span B f).d i).mkQ_surjective w
  apply (characterized e _ _).mp
  rw [←hf]
  exact commutes B f t

theorem onto_src (i : ℤ) : Function.Surjective ((src B f).onH i) := by
  intro a
  obtain ⟨x,rfl⟩ := (At.boundaries (B.endDG X).W (B.endDG X).d i).mkQ_surjective a
  let u : C.W X X i := ⟨read B x,weight B x⟩
  obtain ⟨y,hy⟩ := read_surj B (e.transport i u).property
  have h : C.mul (read B x) (read B f) = C.mul (read B f) (read B y) := by
    rw [hf,hy]
    exact (characterized e u _).mpr rfl
  obtain ⟨t,l,_⟩ := lift_of_commute B f x y h
  exact ⟨cls (span B f) i t,congrArg (cls (B.endDG X) i) l⟩

theorem fill_corner (z : B.chain.Cy X Y i) :
    ∃ (a : B.chain.Cy X X i) (p : B.chain.raw.Hom X Y), p ∈ B.chain.raw.W X Y (i-1) ∧
      B.chain.d X Y p = z.val - B.chain.raw.mul a.val f.val := by
  have w := C.mul_mem' (weight B z) e.cog (show i + -0 = i by omega)
  obtain ⟨a,ha⟩ := read_surj B w
  have t : read B z = read B (passX B f a) := by
    rw [read_X,hf,ha,C.assoc,e.right,C.mul_one]
  obtain ⟨p,hp,h⟩ := (read_eq B z (passX B f a)).mp t
  exact ⟨a,p,hp,h⟩

#print axioms characterized
#print axioms square_read
#print axioms onto_src
#print axioms fill_corner

end HigherReconstruction.Periodic.Cat.DG.Interval
