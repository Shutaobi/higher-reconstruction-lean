import HigherReconstruction.KCNatural

/-! If both ends vanish in cohomology, the entire triangular cycle is a boundary. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG.Interval
open HHPrimitive.COS HHBarMap.DGSide BarCoderivation Enriched
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4300
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]
variable (B : DG k C) {X Y Z : O} {i j l : ℤ}

variable (f : B.chain.Cy X Y 0)

theorem fill {t : Total B X Y} (wt : t ∈ piece B X Y i)
    (closed : delta B f t = 0) {a : B.chain.raw.Hom X X} {b : B.chain.raw.Hom Y Y}
    (ha : a ∈ B.chain.raw.W X X (i-1)) (hb : b ∈ B.chain.raw.W Y Y (i-1))
    (da : B.chain.d X X a = t.1) (db : B.chain.d Y Y b = t.2.1)
    (e : C.Iso X Y 0) (hf : read B f = e.hom) :
    ∃ r ∈ piece B X Y (i-1), delta B f r = t := by
  have both : B.chain.raw.mul t.1 f.val - B.chain.raw.mul f.val t.2.1 - B.chain.d X Y t.2.2 = 0 :=
    congrArg (fun z : Total B X Y => z.2.2) closed
  have ff : f.val ∈ B.chain.raw.W X Y 0 := f.property.1
  let z : B.chain.Cy X Y (i-1) := ⟨B.chain.raw.mul a f.val - B.chain.raw.mul f.val b - t.2.2,
    (B.chain.raw.W X Y _).sub_mem
      ((B.chain.raw.W X Y _).sub_mem (B.chain.raw.mul_mem' ha ff (add_zero _))
        (B.chain.raw.mul_mem' ff hb (zero_add _))) (middle_weight wt), by
      change B.chain.d X Y _ = 0
      rw [map_sub,map_sub,on_left,on_right,da,db]
      exact both⟩
  obtain ⟨u,p,hp,h⟩ := fill_corner B f e hf z
  change B.chain.d X Y p = B.chain.raw.mul a f.val - B.chain.raw.mul f.val b - t.2.2 - B.chain.raw.mul u.val f.val at h
  have du : B.chain.d X X u.val = 0 := u.property.2
  refine ⟨(a-u.val,b,p),⟨(B.chain.raw.W X X _).sub_mem ha u.property.1,hb,hp⟩,?_⟩
  rw [delta_at]
  dsimp only
  rw [map_sub,du,sub_zero,da,db,h,sub_first]
  exact Prod.ext rfl (Prod.ext rfl (by dsimp only;abel))

theorem jointly (e : C.Iso X Y 0) (hf : read B f = e.hom) (w : H (span B f) i)
    (u : (src B f).onH i w = 0) (v : (tgt B f).onH i w = 0) : w = 0 := by
  obtain ⟨z,rfl⟩ := (At.boundaries (span B f).W (span B f).d i).mkQ_surjective w
  obtain ⟨a,ha,da⟩ := (At.zero_iff ((src B f).cycles i z)).mp u
  obtain ⟨b,hb,db⟩ := (At.zero_iff ((tgt B f).cycles i z)).mp v
  exact (At.zero_iff z).mpr (fill B f (i:=i) (t:=z.val) z.property.1 z.property.2
    (a:=a) (b:=b) ha hb da db e hf)

#print axioms fill
#print axioms jointly

end HigherReconstruction.Periodic.Cat.DG.Interval
