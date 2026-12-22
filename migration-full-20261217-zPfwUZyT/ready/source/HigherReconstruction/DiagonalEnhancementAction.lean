import HigherReconstruction.DiagonalEnhancementHom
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

abbrev degreeZero (f : L.ZMap U V 0) := cls (L.hom U V) 0 f

/-- Invertibility in H⁰, not strict inverses on the complexes. -/
structure Match (L : Table.{u,v,w} k S) (U V : S) where
  f : L.ZMap U V 0
  g : L.ZMap V U 0
  gf : L.comp (zero_add 0) (degreeZero g) (degreeZero f) = L.ident U
  fg : L.comp (zero_add 0) (degreeZero f) (degreeZero g) = L.ident V

def Match.rev (m : L.Match U V) : L.Match V U := ⟨m.g,m.f,m.fg,m.gf⟩

def Match.refl (L : Table.{u,v,w} k S) (U : S) : L.Match U U :=
  ⟨⟨L.id U,L.closed U⟩,⟨L.id U,L.closed U⟩,(unitH (L.ident U)).1,(unitH (L.ident U)).1⟩

def post (W : S) (f : L.ZMap U V 0) : Chain (L.hom W U) (L.hom W V) where
  app i := L.m (zero_add i) f.val
  comm i x := by
    rw [L.leibniz,show (L.hom U V).d 0 f.val = 0 from f.property,
      map_zero,LinearMap.zero_apply,zero_add]
    rfl

def pre (W : S) (f : L.ZMap U V 0) : Chain (L.hom V W) (L.hom U W) where
  app i := (L.m (add_zero i)).flip f.val
  comm i x := by
    rw [LinearMap.flip_apply,LinearMap.flip_apply,L.leibniz,
      show (L.hom U V).d 0 f.val = 0 from f.property,map_zero,twist_zero,add_zero]

theorem postH (f : L.ZMap U V 0) (x : L.Hom W U i) :
    onH (post W f) i x = L.comp (zero_add i) (degreeZero f) x := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  rw [degreeZero,comp_cls]
  rfl

theorem preH (f : L.ZMap U V 0) (x : L.Hom V W i) :
    onH (pre W f) i x = L.comp (add_zero i) x (degreeZero f) := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  rw [degreeZero,comp_cls]
  rfl

namespace Match
variable (m : L.Match U V)
theorem post_left (x : L.Hom W U i) : onH (post W m.g) i (onH (post W m.f) i x) = x := by
  rw [postH,postH,← L.reassocH (zero_add 0) (zero_add i) (zero_add i) (zero_add i),
    m.gf,(unitH x).1]

theorem pre_left (x : L.Hom V W i) : onH (pre W m.g) i (onH (pre W m.f) i x) = x := by
  rw [preH,preH,L.reassocH (add_zero i) (add_zero i) (zero_add 0) (add_zero i),
    m.fg,(unitH x).2]

theorem post_quasi (W : S) : Quasi (post W m.f) :=
  quasi_of_bij _ (fun i => ⟨fun {x y} e => (m.post_left x).symm.trans
    ((congrArg (onH (post W m.g) i) e).trans (m.post_left y)),
    fun y => ⟨onH (post W m.g) i y,m.rev.post_left y⟩⟩)

theorem pre_quasi (W : S) : Quasi (pre W m.f) :=
  quasi_of_bij _ (fun i => ⟨fun {x y} e => (m.pre_left x).symm.trans
    ((congrArg (onH (pre W m.g) i) e).trans (m.pre_left y)),
    fun y => ⟨onH (pre W m.g) i y,m.rev.pre_left y⟩⟩)

#print axioms post_quasi
#print axioms pre_quasi
end Match
end Table
end HigherReconstruction.PointRecovery.Morita
end
