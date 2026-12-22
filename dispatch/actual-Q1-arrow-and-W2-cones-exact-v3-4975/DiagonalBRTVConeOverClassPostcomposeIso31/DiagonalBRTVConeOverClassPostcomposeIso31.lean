import HigherReconstruction.DiagonalBRTVMarkedConeClass31
import HigherReconstruction.DiagonalBRTVMappingConePostcompQuasi31
import HigherReconstruction.DiagonalBRTVTestPrecomposeClosed31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! Change the target of a represented cone by an actual invertible
degree-zero class. First move the old f through its genuine boundary
to v⋅u⋅f, then compare the real cones by (v,id). -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalTower (Chain Quasi)
open DiagonalTriangle (mappingCone conePostcompChain31 conePostcompChain_quasi31)
open DiagonalClasses (pick cls_pick)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y V Z : S}

private theorem targetPostcompose_chain_ext31 {C D : DiagonalTower.Cochain.{u,v} k}
    {p q : Chain C D} (h : ∀ n, p.app n = q.app n) : p = q := by
  rcases p with ⟨p,hp⟩
  rcases q with ⟨q,hq⟩
  have e : p = q := funext h
  subst q
  rfl

def Test.changeTargetClosed31 (c : L.Test X Y Z) (f : L.ZMap X V 0) (v : L.ZMap V Y 0)
    (e : c.f = L.zcomp (zero_add (0:ℤ)) v f) : L.Test X V Z where
  f := f
  i := L.zcomp (zero_add (0:ℤ)) c.i v
  h := c.h
  dh := by
    change (L.hom X Z).d (-1) c.h = L.m (zero_add (0:ℤ))
      (L.m (zero_add (0:ℤ)) c.i.val v.val) f.val
    rw [c.dh,e]
    exact (L.reassoc (zero_add (0:ℤ)) (zero_add (0:ℤ)) (zero_add (0:ℤ)) (zero_add (0:ℤ))
      c.i.val v.val f.val).symm

private theorem targetPostcompose_source31 (c : L.Test X Y Z) (f : L.ZMap X V 0)
    (v : L.ZMap V Y 0) (e : c.f = L.zcomp (zero_add (0:ℤ)) v f)
    (W : S) (n : ℤ) (x : (L.hom W X).X n) :
    (L.post W c.f).app n x = (L.post W v).app n ((L.post W f).app n x) := by
  rw [e]
  exact L.reassoc (zero_add (0:ℤ)) (zero_add n) (zero_add n) (zero_add n) v.val f.val x

theorem Test.changeTargetClosed_represents31 (c : L.Test X Y Z) (hc : c.represents)
    (f : L.ZMap X V 0) (m : L.Match V Y)
    (e : c.f = L.zcomp (zero_add (0:ℤ)) m.f f) :
    (c.changeTargetClosed31 f m.f e).represents := by
  intro W
  let l := conePostcompChain31 (L.post W m.f) (L.post W f) (L.post W c.f)
    (targetPostcompose_source31 c f m.f e W)
  have hl : Quasi l := conePostcompChain_quasi31 (L.post W m.f) (L.post W f) (L.post W c.f)
    (targetPostcompose_source31 c f m.f e W) (m.post_quasi W)
  have he : (c.changeTargetClosed31 f m.f e).check W = (c.check W).comp l := by
    apply targetPostcompose_chain_ext31
    intro n
    apply LinearMap.ext
    intro x
    let q : (-1:ℤ)+(n+1)=n := by omega
    change L.m (zero_add n) (L.m (zero_add (0:ℤ)) c.i.val m.f.val) x.1 + L.m q c.h x.2 =
      L.m (zero_add n) c.i.val (L.m (zero_add n) m.f.val x.1) + L.m q c.h x.2
    exact congrArg (fun z => z+L.m q c.h x.2)
      (L.reassoc (zero_add (0:ℤ)) (zero_add n) (zero_add n) (zero_add n) c.i.val m.f.val x.1)
  rw [he]
  exact (hc W).comp hl

theorem coneOverClass_postcompose_invertible31 (f : L.Hom X Y 0) (u : L.Hom Y V 0)
    (hf : L.ConeOverClass31 f Z) (hu : L.Invertible u) :
    L.ConeOverClass31 (L.comp (zero_add (0:ℤ)) u f) Z := by
  obtain ⟨c,hcf,hc⟩ := hf
  obtain ⟨v,huv,hvu⟩ := hu
  let m : L.Match V Y :=
    ⟨pick _ _ v,pick _ _ u,by simpa only [degreeZero,cls_pick] using hvu,
      by simpa only [degreeZero,cls_pick] using huv⟩
  let b := L.zcomp (zero_add (0:ℤ)) m.g c.f
  let d := L.zcomp (zero_add (0:ℤ)) m.f b
  have hv : degreeZero m.f = v := cls_pick _
  have hu' : degreeZero m.g = u := cls_pick _
  have hb : degreeZero b = L.comp (zero_add (0:ℤ)) u f := by
    change DiagonalClasses.cls (L.hom X V) 0 (L.zcomp (zero_add (0:ℤ)) m.g c.f) = _
    rw [← L.comp_cls]
    change L.comp (zero_add (0:ℤ)) (degreeZero m.g) (degreeZero c.f) = _
    rw [hu',hcf]
  have hd : degreeZero d = f := by
    change DiagonalClasses.cls (L.hom X Y) 0 (L.zcomp (zero_add (0:ℤ)) m.f b) = _
    rw [← L.comp_cls]
    change L.comp (zero_add (0:ℤ)) (degreeZero m.f) (degreeZero b) = f
    rw [hv,hb]
    exact (Karoubi.assoc v u f).symm.trans (by rw [huv,(unitH f).2])
  have hd' : L.ConeOverClass31 (degreeZero d) Z := hd.symm ▸ ⟨c,hcf,hc⟩
  obtain ⟨c',ec',hc'⟩ := (coneOverClass31_hasCone d Z).mp hd'
  exact ⟨c'.changeTargetClosed31 b m.f ec',hb,c'.changeTargetClosed_represents31 hc' b m ec'⟩

#print axioms Test.changeTargetClosed31
#print axioms Test.changeTargetClosed_represents31
#print axioms coneOverClass_postcompose_invertible31
end HigherReconstruction.PointRecovery.Morita.Table
end
