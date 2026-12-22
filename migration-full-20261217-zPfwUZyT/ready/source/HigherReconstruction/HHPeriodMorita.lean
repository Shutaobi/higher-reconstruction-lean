import HigherReconstruction.HHPeriodLocalizationPath
import HigherReconstruction.HHPeriodNCCR

/-!
# Recovering thick(M) and the full category along any Morita path

The structures on the two periodic targets are supplied independently.
No common quotient model or Morita representative functor is needed.
Every pair of constructed equivalences comes through the chosen model
of the completed intrinsic quotient at the first vertex.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat.DG
open HHPrimitive.COS
variable {O U O' U' : Type v} {C : Cat.{u} O} {D : Cat.{u} U}
  {C' : Cat.{u} O'} {D' : Cat.{u} U'}
  {f : O → U} {f' : O' → U'} {Q : O} {Q' : O'}
  {F : Functor C D f} {F' : Functor C' D' f'}
  {k : Type u} [Field k] [Enriched k C] [Enriched k D] [Enriched k C'] [Enriched k D']
  {A : DG k C} {A' : DG k C'} {L : DG k D} {L' : DG k D'}
  {a : Model A} {a' : Model A'}

namespace Model

structure Target (a : Model A) (L : DG k D) (M : U) : Prop where
  shifts : C.Shifts
  complete : D.Complete
  fill : D.Fill
  descent : Descends A a.W a.q C.Intrinsic (L.full (D.thickOf M))
  extension : ExtendsTo a.W a.Z.B a.ι (L.full (D.thickOf M))

theorem Target.recover (u : a.Target L (f Q)) (x : Action A L F Q) :
    Nonempty (Span a.Z.B (L.full (D.thickOf (f Q)))) := by
  obtain ⟨r⟩ := DG.recover (x.arrow.recovers x.generator x.booth x.period)
    (x.arrow.toThick x.generator).roof a.cones u.shifts a.quotient a.closure
    u.descent u.extension ((D.thickOf_thick _).complete u.complete) (full_fill _ u.fill)
  exact ⟨r.span⟩

theorem common
    (x : Action A L F Q) (x' : Action A' L' F' Q')
    (u : a.Target L (f Q)) (u' : a'.Target L' (f' Q'))
    (p : Path A.world A'.world) (h : p.Models a a') :
    Nonempty (Path a.Z (L.full (D.thickOf (f Q))).world) ∧
    Nonempty (Path a.Z (L'.full (D'.thickOf (f' Q'))).world) := by
  obtain ⟨l⟩ := u.recover x
  obtain ⟨r⟩ := u'.recover x'
  obtain ⟨z⟩ := p.localize a a' h
  exact ⟨⟨l.path⟩,⟨z.comp r.path⟩⟩

theorem full
    {B S B' S' : AlgebraDG k} {b : Booth B S} {b' : Booth B' S'} {M : U} {M' : U'}
    (t : Presentation b A L F Q M) (t' : Presentation b' A' L' F' Q' M')
    (w : PeriodUnit S (-2)) (w' : PeriodUnit S' (-2))
    (u : a.Target L (f Q)) (u' : a'.Target L' (f' Q'))
    (p : Path A.world A'.world) (h : p.Models a a')
    (gen : D.Generator M) (gen' : D'.Generator M') :
    Nonempty (Path a.Z L.world) ∧ Nonempty (Path a.Z L'.world) ∧
    Nonempty (Path L.world L'.world) := by
  obtain ⟨⟨e⟩,⟨e'⟩⟩ := common (t.action w) (t'.action w') u u' p h
  let z := e.comp (L.exhaust (gen.replace t.iso))
  let z' := e'.comp (L'.exhaust (gen'.replace t'.iso))
  exact ⟨⟨z⟩,⟨z'⟩,⟨z.symm.comp z'⟩⟩

end Model
end Cat.DG

end HigherReconstruction.Periodic
