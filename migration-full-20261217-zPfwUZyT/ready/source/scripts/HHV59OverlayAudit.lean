import HigherReconstruction.D5GeoCompletedChartOrientation
import HigherReconstruction.DiagonalSelectedTwCMProbes
import HigherReconstruction.DiagonalSelectedTwAllCM
import HigherReconstruction.DiagonalSelectedTwMeasuredModel
import HigherReconstruction.DiagonalSelectedTwFlowColumns
import HigherReconstruction.DiagonalSelectedTwFlowRaw
import HigherReconstruction.DiagonalSelectedTwFlowHulls
import HigherReconstruction.DiagonalSelectedTwFlowSimple
import HigherReconstruction.NQModule
import HigherReconstruction.NQMarked
import HigherReconstruction.NQCurve
import HigherReconstruction.NQLive
import HigherReconstruction.NQCut
import HigherReconstruction.NQPeriod
import HigherReconstruction.OddRoofDRLiteralTaylorReadback
import HigherReconstruction.OddRoofDRLiteralTaylorEvaluation
import HigherReconstruction.DiagonalSelectedTwFlowPacket
import HigherReconstruction.DiagonalSelectedTwFlowContact
import HigherReconstruction.NQMorita
import HigherReconstruction.DiagonalSelectedTwFlowApplication
import HigherReconstruction.HRFormsPrefix
import HigherReconstruction.NQBooth
import HigherReconstruction.NQQuotient
import HigherReconstruction.NRCarry
import HigherReconstruction.DiagonalSelectedTwFlowCycle
import HigherReconstruction.DiagonalSelectedTwNearIdentity

#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.affine_parameter
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.Extended.reorient
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.Extended.composition_word
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.Extended.composition_marks
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.Universal.composition
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.on_endomorphisms
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.delete_on_endomorphisms
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.cm_at
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.on_probes
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.chosenReps
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.same_module_at
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.same_leg
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.locus
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.upwards
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.two
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Buchweitz.onto
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Buchweitz.reflects
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Buchweitz.classified
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived.MeasuredModel.reps
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived.all_ordinary
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.retains_zero
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.retains_X
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.transferred
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.Marked.chart
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.Marked.shape
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.Marked.folded
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.Marked.marked_route
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.Marked.raw_route
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.Marked.from_paths
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.Marked.from_primitive
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.Buchweitz
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.Buchweitz.realizes
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.Buchweitz.reflects
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.Buchweitz.classification
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected.recognized
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected.same_probe
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected.same_embedding
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.NCCRData.marked_selected
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence.ordinary_selected
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.readObject
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.selectedComparison
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.object_live
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.column_live
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.point
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.support_eq
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.contains_point
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.restrict_column
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.recover_column
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.at_period
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.exactPeriod
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.derived_cut
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.readTaylor_exact
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.readTaylor_filtered
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.readTaylor_repeated
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.tensorRow_at
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.tensor_evaluation_unique
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.tensor_evaluation
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.from_legs
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.marked_left
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.marked_right
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.primitive_packet
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.through_packet
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.recover_supported
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.reconstruct
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Transport.from_comparisons
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Transport.reconstruct
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.Pieces.formal_horizontal
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.Pieces.formal_vertical
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.Pieces.formal_pair
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.Pieces.formal_split
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.Nonpositive
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.supply
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.column_mark
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.exact_map
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.representative
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.order_cm
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.quotient
#print axioms HigherReconstruction.Periodic.Cat.Path.marked_generator
#print axioms HigherReconstruction.Periodic.Cat.Path.marked_end
#print axioms HigherReconstruction.Periodic.Cat.Path.transport_regular
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Transport.on_models
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Transport.cycle
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Transport.cycle_at
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.gain
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.improves
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.cauchy
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.reversible
