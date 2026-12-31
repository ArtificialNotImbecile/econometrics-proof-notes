import Econometrics

-- Align
#print axioms Identification.Tail.R_pos
#print axioms Identification.Tail.constant_R
#print axioms Identification.Tail.align
#print axioms Identification.Tail.aligned_limit
#print axioms Identification.Tail.down
#print axioms Identification.Tail.up
#print axioms Identification.Tail.move_down
#print axioms Identification.Tail.move_up

-- AllSites
#print axioms Identification.Tail.perm_law
#print axioms Identification.Tail.neg_law
#print axioms Identification.Tail.odds_order
#print axioms Identification.Tail.Shape.positive
#print axioms Identification.Tail.Shape.ordered
#print axioms Identification.Tail.Shape.all_sites

-- Binary
#print axioms Binary.total_pos
#print axioms Binary.block_bound
#print axioms Binary.cell_bound
#print axioms Binary.factor
#print axioms Binary.zero_at_truth
#print axioms Binary.separation
#print axioms Binary.integrable_cell
#print axioms Binary.commute
#print axioms Binary.at_truth
#print axioms Binary.positive_test
#print axioms Binary.reverse_law
#print axioms Binary.ordered_distinct
#print axioms Binary.identified
#print axioms Binary.slope_identified

-- BinaryDesign
#print axioms Identification.Link.regular
#print axioms Identification.Link.coord
#print axioms Identification.Link.identifies_iff
#print axioms Identification.Link.test
#print axioms Identification.Link.minimum_iff
#print axioms Identification.Link.constant_fails
#print axioms Identification.Link.lower_two

-- Bridge
#print axioms Identification.Tail.subseq
#print axioms Identification.Tail.lim_zero
#print axioms Identification.Tail.test_limit
#print axioms Identification.Tail.small_exp
#print axioms Identification.Tail.small_inv
#print axioms Identification.Tail.last_pair
#print axioms Identification.Tail.bridge

-- Certificate
#print axioms Identification.prob_atomic
#print axioms Identification.Regular.integrable
#print axioms Identification.atomic_integral
#print axioms Identification.translated_apply
#print axioms Identification.translated_independent
#print axioms Identification.recover

-- Chords
#print axioms Identification.Tail.area_add
#print axioms Identification.Tail.area_mul
#print axioms Identification.Tail.bows
#print axioms Identification.Tail.bows_right
#print axioms Identification.Tail.exp_strict
#print axioms Identification.Tail.split_sign

-- Classification
#print axioms Identification.Tail.logit_design
#print axioms Identification.Tail.three_period_iff
#print axioms Identification.Tail.minimum_three_iff
#print axioms Identification.Tail.no_short_design

-- Classify
#print axioms Identification.Tail.Bridge.at_pole
#print axioms Identification.Tail.Bridge.double
#print axioms Identification.Tail.Bridge.pure
#print axioms Identification.Tail.Bridge.classify
#print axioms Identification.Tail.increasing_rates

-- Criterion
#print axioms Identification.finite_witness
#print axioms Identification.collision
#print axioms Identification.criterion

-- DesignRules
#print axioms Identification.Link.permute
#print axioms Identification.Link.add_trial
#print axioms Identification.Link.extend
#print axioms Identification.Link.larger
#print axioms Identification.Link.sharp

-- Duo
#print axioms Identification.Duo.upper
#print axioms Identification.Duo.no_pair
#print axioms Identification.Duo.mixed_cells
#print axioms Identification.Duo.mixed_score
#print axioms Identification.Duo.no_equal_laws

-- DuoSharp
#print axioms Identification.Duo.zero_g
#print axioms Identification.Duo.distinct
#print axioms Identification.Duo.repeated
#print axioms Identification.Duo.lower
#print axioms Identification.Duo.minimum_four
#print axioms Identification.Duo.exact_minimum
#print axioms Identification.Duo.three_iff

-- EdgeTests
#print axioms Identification.Tail.edge_deriv
#print axioms Identification.Tail.swap_at
#print axioms Identification.Tail.swap_test
#print axioms Identification.Tail.limit_edge
#print axioms Identification.Tail.left_test
#print axioms Identification.Tail.right_test
#print axioms Identification.Tail.edge_zero
#print axioms Identification.Tail.from_cell
#print axioms Identification.Tail.edge_sign

-- Equal
#print axioms Identification.Tail.pole_contradiction
#print axioms Identification.Tail.equal_repeat
#print axioms Identification.Tail.equal_distinct
#print axioms Identification.Tail.equal_logistic

-- ExactHull
#print axioms Identification.surrounds
#print axioms Identification.zero_in_hull

-- Examples
#print axioms Identification.Tail.secant_strict
#print axioms Identification.Tail.ratio_strict
#print axioms Identification.Tail.ratio_left
#print axioms Identification.Tail.ratio_right
#print axioms Identification.Tail.realization
#print axioms Identification.Tail.sharp_family

-- Fast
#print axioms Identification.Tail.Bridge.D_lim
#print axioms Identification.Tail.Bridge.inv_eq
#print axioms Identification.Tail.Bridge.inv_first
#print axioms Identification.Tail.Bridge.inv_second
#print axioms Identification.Tail.Bridge.odds_second

-- FastRoots
#print axioms Identification.Tail.Bridge.fast_exclude

-- FiniteClassification
#print axioms Identification.Tail.FiniteOdds.Expansion.pos
#print axioms Identification.Tail.FiniteOdds.Expansion.ends
#print axioms Identification.Tail.FiniteOdds.Expansion.shift
#print axioms Identification.Tail.FiniteOdds.Expansion.chain
#print axioms Identification.Tail.FiniteOdds.Expansion.shape
#print axioms Identification.Tail.FiniteOdds.signed_three
#print axioms Identification.Tail.FiniteOdds.signed_minimum

-- Inversion
#print axioms Identification.Tail.Shape.greatest_zero

-- Link
#print axioms Binary.link_strictMono
#print axioms Binary.link_continuous
#print axioms Binary.link_limits
#print axioms Binary.link_odds
#print axioms Binary.midpoint
#print axioms Binary.outside_odds
#print axioms Binary.outside_inverse
#print axioms Binary.pair_block
#print axioms Binary.model_eq
#print axioms Binary.four_period_identification

-- Modes
#print axioms Identification.Duo.five
#print axioms Identification.Duo.g_shift
#print axioms Identification.Duo.rep
#print axioms Identification.Duo.eliminate
#print axioms Identification.Duo.double_zero

-- Orientation
#print axioms Identification.Duo.diff
#print axioms Identification.Duo.linear_limit
#print axioms Identification.Duo.signed
#print axioms Identification.Duo.single_zero

-- Peel
#print axioms Identification.Tail.FiniteOdds.lead
#print axioms Identification.Tail.FiniteOdds.top
#print axioms Identification.Tail.FiniteOdds.bottom
#print axioms Identification.Tail.FiniteOdds.last_term
#print axioms Identification.Tail.FiniteOdds.peel
#print axioms Identification.Tail.FiniteOdds.telescope

-- Quadratic
#print axioms Identification.Quad.enumerate
#print axioms Identification.Quad.six_mixed
#print axioms Identification.Quad.four_mixed
#print axioms Identification.Quad.failure
#print axioms Identification.Quad.pairing_six
#print axioms Identification.Quad.expand
#print axioms Identification.Quad.scaled

-- QuadraticAlgebra
#print axioms Identification.Quad.reverse_eq
#print axioms Identification.Quad.tails
#print axioms Identification.Quad.relation
#print axioms Identification.Quad.curvature
#print axioms Identification.Quad.impossible

-- Ratio
#print axioms Identification.Tail.ex_ne
#print axioms Identification.Tail.B_first
#print axioms Identification.Tail.B_second
#print axioms Identification.Tail.B_convex
#print axioms Identification.Tail.ratio_pos
#print axioms Identification.Tail.ratio_eq
#print axioms Identification.Tail.ratio_cont
#print axioms Identification.Tail.reciprocal
#print axioms Identification.Tail.flip
#print axioms Identification.Tail.affine_convex
#print axioms Identification.Tail.ratio_convex

-- Rational
#print axioms RationalPanel.isolate
#print axioms RationalPanel.Link.total_pos
#print axioms RationalPanel.Link.lower
#print axioms RationalPanel.Link.upper
#print axioms RationalPanel.Link.shape
#print axioms RationalPanel.oriented
#print axioms RationalPanel.Link.min_unique
#print axioms RationalPanel.Link.max_unique
#print axioms RationalPanel.Link.truth
#print axioms RationalPanel.Link.expansion
#print axioms RationalPanel.Link.endpoints

-- Recover
#print axioms Identification.Tail.cont_odds
#print axioms Identification.Tail.fill_point
#print axioms Identification.Tail.recover
#print axioms Identification.Tail.two_modes
#print axioms Identification.Tail.from_duo
#print axioms Identification.Tail.Bridge.d_zero
#print axioms Identification.Tail.Bridge.u_zero

-- RepeatSite
#print axioms Identification.Tail.duplicate_frame
#print axioms Identification.Tail.repeat_fails

-- Resonance
#print axioms Identification.Duo.factor
#print axioms Identification.Duo.rem_pos
#print axioms Identification.Duo.evaluate
#print axioms Identification.Duo.separate
#print axioms Identification.Duo.rev_law
#print axioms Identification.Duo.ordered
#print axioms Identification.Duo.three_suffices
#print axioms Identification.Duo.minimum_three

-- Scale
#print axioms Identification.Tail.rescaled_test
#print axioms Identification.Tail.test_smul
#print axioms Identification.Tail.rescale_ne
#print axioms Identification.Tail.J_limit
#print axioms Identification.Tail.unit_scale
#print axioms Identification.Tail.frame

-- Secant
#print axioms Identification.Tail.E_zero
#print axioms Identification.Tail.E_eq
#print axioms Identification.Tail.E_pos
#print axioms Identification.Tail.B_pos
#print axioms Identification.Tail.B_eq
#print axioms Identification.Tail.E_smooth
#print axioms Identification.Tail.B_smooth
#print axioms Identification.Tail.off_positive
#print axioms Identification.Tail.curvature
#print axioms Identification.Tail.E_first
#print axioms Identification.Tail.E_second
#print axioms Identification.Tail.E_convex

-- SeparationTest
#print axioms Identification.functional
#print axioms Identification.projected_separator
#print axioms Identification.Link.edge_limit
#print axioms Identification.Link.edge_left
#print axioms Identification.Link.edge_right
#print axioms Identification.Link.mixed_separator
#print axioms Identification.Link.pair_limit
#print axioms Identification.Link.tangent

-- Sharp
#print axioms Identification.Quad.repeated_fails
#print axioms Identification.Quad.no_three
#print axioms Identification.Quad.path4
#print axioms Identification.Quad.four_suffices
#print axioms Identification.Quad.minimum_four
#print axioms Identification.Quad.minimum_logistic

-- Single
#print axioms Identification.Link.empty_pos
#print axioms Identification.Link.single_odds
#print axioms Identification.Link.Spectrum.mix_ne
#print axioms Identification.Link.Spectrum.moment
#print axioms Identification.Link.Spectrum.unique
#print axioms Identification.Link.Spectrum.sufficient

-- Slow
#print axioms Identification.Tail.quotient_limit
#print axioms Identification.Tail.left_small
#print axioms Identification.Tail.Bridge.low_res
#print axioms Identification.Tail.Bridge.slow_extra

-- TailData
#print axioms Identification.Tail.at_neg
#print axioms Identification.Tail.at_pos
#print axioms Identification.Tail.Ends.left_at
#print axioms Identification.Tail.Ends.right_at
#print axioms Identification.Tail.Ends.inv
#print axioms Identification.Tail.Ends.low_zero
#print axioms Identification.Tail.Ends.high_zero
#print axioms Identification.Tail.test_eq
#print axioms Identification.Tail.test_con
#print axioms Identification.Tail.center
#print axioms Identification.Tail.recenter

-- TailMain
#print axioms Identification.Tail.reverse_odds
#print axioms Identification.Tail.reverse_ends
#print axioms Identification.Tail.reverse_law
#print axioms Identification.Tail.reverse_id
#print axioms Identification.Tail.identifies_iff_shape
#print axioms Identification.Tail.no_two
#print axioms Identification.Tail.three_minimum
#print axioms Identification.Tail.minimum_iff_shape

-- TailRoots
#print axioms Identification.Tail.lin_mode
#print axioms Identification.Tail.lin_root
#print axioms Identification.Tail.product_small
#print axioms Identification.Tail.next_root
#print axioms Identification.Tail.three_roots

-- TailScore
#print axioms Identification.Tail.score_eq
#print axioms Identification.Tail.Shape.scaled
#print axioms Identification.Tail.Shape.conditional
#print axioms Identification.Tail.Shape.truth
#print axioms Identification.Tail.Shape.alternative
#print axioms Identification.Tail.Shape.separate

-- ThreeLower
#print axioms Identification.Quad.six_last
#print axioms Identification.Quad.exponential_deriv
#print axioms Identification.Quad.low_deriv
#print axioms Identification.Quad.high_deriv
#print axioms Identification.Quad.tail_signs
#print axioms Identification.Quad.score_zero
#print axioms Identification.Quad.distinct_fails

-- ThreeRoots
#print axioms Identification.Rigidity.tri_zero

-- Two
#print axioms Identification.Link.odds_pos
#print axioms Identification.Link.odds_mono
#print axioms Identification.Link.pair_mixed
#print axioms Identification.Link.shift_product
#print axioms Identification.Link.logistic_of_pair
#print axioms Identification.Link.path_pos
#print axioms Identification.Link.pair_of_logistic
#print axioms Identification.Link.two_iff
#print axioms Identification.Link.minimum_two_iff
