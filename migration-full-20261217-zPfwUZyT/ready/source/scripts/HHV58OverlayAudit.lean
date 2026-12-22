import HigherReconstruction.HHBCKLocalize
import HigherReconstruction.HHBCKRestriction
import HigherReconstruction.HHBCKOrdinaryExt
import HigherReconstruction.HHBCKPullLinear
import HigherReconstruction.HHBCKBCLStatement
import HigherReconstruction.HHBCKRestrictionSquare
import HigherReconstruction.HHBCKAdjoin
import HigherReconstruction.HHBCKOrdinaryNCCR
import HigherReconstruction.DiagonalSelectedTwWideTest
import HigherReconstruction.DiagonalSelectedTwActualRoute
import HigherReconstruction.DiagonalSelectedTwAssembled
import HigherReconstruction.MTOriginal
import HigherReconstruction.MUOriginal
import HigherReconstruction.OddRoofDRLiteralSourceBlock
import HigherReconstruction.HRFormsPackWords
import HigherReconstruction.DiagonalSelectedTwThroughFree
import HigherReconstruction.DiagonalSelectedTwOriginalRegular
import HigherReconstruction.DiagonalSelectedTwDerived
import HigherReconstruction.DiagonalSelectedTwDerivedReturn
import HigherReconstruction.DiagonalSelectedTwExactPrinted
import HigherReconstruction.OddRoofDRLiteralSourceRead
import HigherReconstruction.OddRoofDRLiteralTaylorDiagonal
import HigherReconstruction.HHBCKGeometric
import HigherReconstruction.HHBCKWindow
import HigherReconstruction.MVCover
import HigherReconstruction.OddRoofDRLiteralSelectedDiagonal
import HigherReconstruction.OddRoofDRLiteralSourceSquare
import HigherReconstruction.MWFrame
import HigherReconstruction.DiagonalSelectedTwLiteralEntry
import HigherReconstruction.MXRep
import HigherReconstruction.MYOrder
import HigherReconstruction.HRFormsPacking
import HigherReconstruction.HHBCKFixedPhi
import HigherReconstruction.DiagonalSelectedTwFlowCoordinates
import HigherReconstruction.DiagonalSelectedTwFlowProjection
import HigherReconstruction.NQDepth
import HigherReconstruction.MZSelected
import HigherReconstruction.NQTakahashi

#print axioms HigherReconstruction.HHBarMap.LiteralK.augmentationIso_hom
#print axioms HigherReconstruction.HHBarMap.LiteralK.localized_read_value
#print axioms HigherReconstruction.HHBarMap.LiteralK.augmentation_factor
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.Arrow.pull_homotopic
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.Arrow.restrictK_quasi
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.Arrow.restrictD
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.Arrow.restrictD_fac
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.Arrow.restrictD_map
#print axioms HigherReconstruction.PeifferBar.NCCR.ordinaryRead
#print axioms HigherReconstruction.PeifferBar.NCCR.global_iff
#print axioms HigherReconstruction.PeifferBar.NCCR.matlis_iff
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.Arrow.additiveK
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.Arrow.linearK
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.Arrow.additiveD
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.Arrow.linearD
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.Arrow.pullConcentrated
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.Arrow.pullShift
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.Arrow.restrictExt
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.native_on_adjoin
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.Arrow.restrictNormal
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.Arrow.restrictNormal_square
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.linearAdjoin
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.linear_restriction
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.derived_global
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.nativeOrdinary
#print axioms HigherReconstruction.PeifferBar.NCCR.BCL.ordinary_three
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.Restriction.chain
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.Restriction.dg
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.Restriction.regular
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.Restriction.regular_quasi
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.Restriction.regular_unit
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.Restriction.compare
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.Restriction.read_regular
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.Restriction.at_base
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.Restriction.quasi
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.match_resolution
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.Restriction.base
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.Restriction.fst
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.Restriction.snd
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.Restriction.in_standard
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.Restriction.marked
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.Restriction.route
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.multiply
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.indexed
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.pieces_quasi
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.piece_arrow
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.pieces
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.pieces_bijective
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.restore
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.NCCRData.Initial
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.NCCRData.station
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.NCCRData.marked_mf
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence.Initial
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence.station
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence.ordinary_mf
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.canonical_source_block_square
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.Pieces.faces
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.Pieces.ext_pair
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.Pieces.signs_as_split
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.Pieces.words_identity
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.fixed
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.at_algebra
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.enter
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.literal_ok
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.step
#print axioms HigherReconstruction.PointRecovery.Morita.DGRight.along
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Replacement.include_one
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Replacement.regular
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Replacement.pointed
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Replacement.each
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived.from_comparisons
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived.profile
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived.reconstruct
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Derived.one_block
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Derived.stable_supported_at
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Derived.one_pair
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Derived.tower
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Derived.stable_supported
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived.printed
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived.printed_at
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.source_cut_cast
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.source_placed
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.source_local_read
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.canonical_diagonal_injective
#print axioms HigherReconstruction.PeifferBar.Adjoined.NativeInput.ordinary
#print axioms HigherReconstruction.PeifferBar.Adjoined.NativeInput.localized
#print axioms HigherReconstruction.PeifferBar.Adjoined.native_window
#print axioms HigherReconstruction.Periodic.Support.Cover.precisely
#print axioms HigherReconstruction.Periodic.Support.Cover.commonQuot
#print axioms HigherReconstruction.Periodic.Support.Cover.commonQuot_mk
#print axioms HigherReconstruction.Periodic.Support.Cover.toCover
#print axioms HigherReconstruction.Periodic.Support.Cover.toCover_at
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.selected_diagonal_injective
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.selected_source_block_square
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.selected_source_square
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.probeSlots
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.coeffs
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.coded
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.originalFrame
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.ordinary_orlov
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.ordinary_coker
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.ordinary_entry
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.full_source
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.adjusted_source
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.Orlov.endFromFrame
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.probe
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.literal
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.assigned
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.rep
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.stable
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.SupportOrder
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.on_iso
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.assigned_order
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.Pieces.alphabet
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.Pieces.atom_pack
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.Pieces.coeff_raw
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.Pieces.coeff_split
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.source_slice
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.Seed.present_at
#print axioms HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex.Seed.mark_at
#print axioms HigherReconstruction.PeifferBar.Adjoined.native_fixed_phi
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.vanishes
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.from_coordinates
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.partial_map
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.erase_map
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.project
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.Project.series
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.Project.right
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.relation
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.preserve
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.paired_weak
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.paired_cm
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.base_depth
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.IsCM
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.original_cm
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.Classification
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.order_of_cm
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.realize
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected.named
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected.column_mark
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected.literal
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected.designated
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected.same_column
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.CM
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.nf
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.zero_iff_free
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.stableAt
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.support_eq
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.supp
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.inv
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.ClosedUnder
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.upwards
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.Theorem66
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.Theorem66.singular
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.Theorem66.two
