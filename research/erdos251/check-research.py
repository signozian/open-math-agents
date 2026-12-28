"""Rebuild the pinned Erdos 251 statement and jointly audit the research proofs.

Run with Python 3.10+ and the path to the pinned formal-conjectures checkout.
Build FormalConjecturesUtil in that checkout first. Each research directory
keeps its own numerical tests and paper. This script checks the Lean code.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

REV = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
TARGET = 'FormalConjectures.ErdosProblems.251'
STUDIES = ('window-sieve', 'marked-moments', 'one-gap', 'paired-positions',
           'weighted-tails', 'finite-transfer', 'divisor-spectrum', 'one-bit',
           'divisor-weights', 'stable-words', 'hankel-sieve', 'joint-sieve', 'cluster-density', 'short-history', 'semiprime-words', 'prime-cantor', 'position-thresholds', 'position-reports', 'prime-thinning', 'prime-erasures', 'fixed-zero', 'critical-grid', 'punctured-zero', 'exact-residues', 'local-shifts', 'positive-collisions', 'carry-deficit', 'average-zero', 'empty-intervals', 'projective-bands', 'principal-quotients', 'critical-returns')
PRINCIPAL = (
    'Dichotomy251.single_trial_iff', 'OneGap251.pinned_iff', 'RankClass251.pinned',
    'Cell251.target_frequency', 'Cell251.fixed_rule', 'Spectrum251.online_pinned',
    'Spectrum251.logarithmic_pinned', 'Boolean251.direct_pinned',
    'Boolean251.fixed_thresholds', 'Divisor251.Growth.half_plane',
    'Divisor251.survivor_bound', 'Window251.weighted_code',
    'Window251.weighted_stability', 'Window251.true_word', 'Window251.pivot_pinned',
    'Hankel251.zero_free', 'Hankel251.coeff_eq', 'Hankel251.no_pole',
    'Return251.Critical.small', 'Return251.Critical.shear', 'Return251.Critical.level_eq',
    'Return251.line_exists', 'Return251.line_unique', 'Return251.Critical.half',
    'Return251.Critical.of_half', 'Return251.Critical.make', 'Return251.Critical.onto',
    'Return251.Critical.coordinates', 'Return251.Critical.injective', 'Return251.level_zero',
    'Return251.Critical.level_mono', 'Return251.Critical.origin', 'Return251.Critical.positive',
    'Return251.Critical.card', 'Return251.closed_iff', 'Return251.half_iff',
    'Return251.Critical.exclusive', 'Return251.Critical.strict_exclusive', 'Return251.Critical.closed',
    'Return251.Critical.opened', 'Return251.Critical.initial', 'Return251.Critical.initial_miss',
    'Return251.exact_iff', 'Return251.Critical.zero_touch', 'Return251.Critical.exact_late',
    'Return251.Critical.right_shift', 'Return251.Critical.left_shift', 'Return251.Critical.right_late',
    'Return251.Critical.upper_count', 'Return251.Critical.lower_count', 'Return251.Critical.complete',
    'Return251.Critical.return_levels', 'Return251.Critical.closed_on_return', 'Return251.aligned',
    'Return251.rational_count', 'Return251.irrational_count', 'Return251.Critical.before',
    'Return251.Critical.band', 'Return251.Critical.two', 'Return251.Critical.first_excess',
    'Return251.Critical.criterion', 'Return251.number_floor', 'Return251.predicted',
    'Return251.Critical.open_margin', 'Return251.Critical.aligned_hit', 'Return251.omit_last',
    'Return251.Critical.strict', 'Return251.Critical.near_open', 'Return251.Critical.integral_margin',
    'Return251.Critical.scaled_margin', 'Return251.primitive', 'Return251.from_signs',
    'Return251.box_signs', 'Return251.pinned_critical', 'Return251.standard_critical',
    'Return251.pinned_two_iff', 'Return251.pinned_first', 'Return251.below_denominator',
    'Return251.pinned_range', 'Return251.Critical.rate_gap', 'Return251.Critical.approach',
    'Return251.Critical.rate_upper', 'Return251.Critical.supremum', 'Return251.pinned_open_iff',
    'Return251.Critical.isolate', 'Return251.Critical.unique_max', 'Return251.Critical.jump',
    'Return251.reflected', 'Return251.reflect_closed', 'Return251.reflect_open',
    'Return251.upper_price', 'Return251.negative_primitive', 'Return251.reflected_jump',
    'Return251.jump_box', 'Return251.first_part', 'Return251.determinant_bound',
    'Return251.short_determinant', 'Return251.triple_short', 'Return251.Spans.subset',
    'Return251.pack_positive', 'Return251.joint_spans', 'Return251.joint_envelope',
    'Return251.initial_envelope', 'Return251.room', 'Return251.Separated.hit',
    'Return251.LowPrice.frequencies', 'Return251.lower_count', 'Return251.price_iff',
    'Return251.LowPrice.uniform', 'Return251.LowPrice.all_if_hit', 'Return251.standard_price',
    'Return251.pinned_price', 'Return251.standard_radii', 'Return251.pinned_radii',
    'Return251.sharp_standard', 'Return251.sharp_pinned', 'Return251.standard_large',
    'Return251.pinned_large', 'Return251.jump_bits', 'Return251.jump_double',
    'Return251.standard_jump', 'Return251.pinned_jump', 'Return251.LowPrice.no_zero',
    'Return251.Critical.sandwich', 'Return251.Critical.no_exception', 'Return251.pinned_measured',
    'Return251.farey_exists', 'Return251.cleared', 'Return251.FareyTime.unit_error',
    'Return251.FareyTime.coordinates', 'Return251.Critical.late', 'Return251.Critical.positive_time',
    'Return251.Critical.positive_period', 'Return251.add_point', 'Return251.Critical.early',
    'Return251.FareyTime.far', 'Return251.slope_fits', 'Return251.slope_identity',
    'Return251.quotient_controls', 'Return251.zero_correction', 'Return251.positive_case',
    'Return251.negative_case', 'Return251.farey_upper', 'Return251.copy_slope',
    'Return251.FareyTime.maximizers', 'Return251.FareyTime.maximum', 'Return251.terminal_hit',
    'Return251.terminal_count', 'Return251.terminal_best', 'Return251.Critical.rational_peak',
    'Return251.exists_rate', 'Return251.Critical.least', 'Return251.Critical.ceiling',
    'Return251.Critical.tight', 'Return251.Critical.unattained', 'Return251.Critical.factor_iff',
    'Return251.pinned_factor_iff', 'Return251.factor_floor', 'Return251.low_reflect',
    'Return251.best_reflect', 'Return251.supremum_interval', 'Return251.boxed_rate',
    'Return251.critical_upper', 'Return251.decimal_guard', 'Return251.reflected_factor',
    'Return251.first_arc', 'Return251.second_arc', 'Return251.first_digits',
    'Return251.second_digits', 'Return251.pinned_ratio_iff', 'Return251.profile_peak',
    'Return251.Jump.identity', 'Return251.Critical.positive_rate', 'Return251.best_closed_upper',
    'Return251.best_open_upper', 'Return251.open_above', 'Return251.smaller_capture',
    'Return251.rate_order', 'Return251.strict_order', 'Return251.left_limit',
    'Return251.jump_positive', 'Return251.prime_digits', 'Return251.pinned_digits',
    'Return251.pinned_jump_iff', 'Return251.small_neighborhood', 'Return251.Boundary.lower',
    'Return251.Boundary.attained', 'Return251.Boundary.forces', 'Return251.standard_boundary',
    'Return251.doubled_boundary', 'Return251.boundary_same', 'Return251.boundary_size',
    'Return251.standard_denominator', 'Return251.pinned_denominator', 'Return251.extended_two_values',
    'Principal251.rep_step', 'Principal251.rep_bit', 'Principal251.stripe_bit',
    'Principal251.cover_bit', 'Principal251.small_factor', 'Principal251.candidate_bit',
    'Principal251.merge_eval', 'Principal251.Marks.low', 'Principal251.Marks.high',
    'Principal251.marked_sieve', 'Principal251.first_prime', 'Principal251.NextPrime.pass',
    'Principal251.NextPrime.take', 'Principal251.single_bit', 'Principal251.AtCut.join',
    'Principal251.AtCut.evaluate', 'Principal251.read_prime', 'Principal251.coefficient_size',
    'Principal251.additive_size', 'Principal251.combination', 'Principal251.Unity.best',
    'Principal251.Unity.price', 'Principal251.price_mono', 'Principal251.Unity.covers',
    'Principal251.Covers.refl', 'Principal251.Covers.trans', 'Principal251.saw_neg',
    'Principal251.saw_zero', 'Principal251.saw_add', 'Principal251.saw_sub',
    'Principal251.saw_positive', 'Principal251.saw_negative', 'Principal251.saw_size',
    'Principal251.offset_window', 'Principal251.energy_range', 'Principal251.energy_stay',
    'Principal251.jump_shift', 'Principal251.energy_jump', 'Principal251.pulse_add',
    'Principal251.point_add', 'Principal251.turn_level', 'Principal251.turn_real',
    'Principal251.turn_bound', 'Principal251.turn_alternatives', 'Principal251.turn_phase',
    'Principal251.offset_change', 'Principal251.shifted_reciprocity', 'Principal251.pulse_bound',
    'Principal251.pulse_trivial', 'Principal251.level_zero', 'Principal251.start_values',
    'Principal251.residue_eval', 'Principal251.residue_zero', 'Principal251.turn_exact',
    'Principal251.restore_eq', 'Principal251.low_interval', 'Principal251.restore_high',
    'Principal251.restore_low', 'Principal251.two_energies', 'Principal251.increase_gap',
    'Principal251.Unity.advance', 'Principal251.pull_error', 'Principal251.pull_back',
    'Principal251.digit_covers', 'Principal251.Straddle.left', 'Principal251.Straddle.right',
    'Principal251.Straddle.unit', 'Principal251.Straddle.scale', 'Principal251.abs_difference',
    'Principal251.reciprocal_angle', 'Principal251.Unity.scale_bound', 'Principal251.Run.covers',
    'Principal251.Run.regular', 'Principal251.Run.back', 'Principal251.angle_slack',
    'Principal251.Fits.next', 'Principal251.Fits.terminal', 'Principal251.one_control',
    'Principal251.Run.control', 'Principal251.lift_pair', 'Principal251.Run.reverse',
    'Principal251.start_regular', 'Principal251.start_angle', 'Principal251.start_pulse',
    'Principal251.Run.pulse_limit', 'Principal251.Run.two_arguments', 'Principal251.whole_chord',
    'Principal251.missed_chord', 'Principal251.interior_chord', 'Principal251.hit_chord',
    'Principal251.tally_sum', 'Principal251.tally_trivial', 'Principal251.smooth_lower',
    'Principal251.smooth_upper', 'Principal251.smooth_total', 'Principal251.smooth_error',
    'Principal251.pulse_accurate', 'Principal251.Run.accurate', 'Principal251.Accurate.translated',
    'Principal251.phase_left', 'Principal251.phase_pulse', 'Principal251.pulse_shift',
    'Principal251.chosen_arc', 'Principal251.Run.large_arc', 'Principal251.Run.excess',
    'Principal251.Excess.fails', 'Principal251.act_initial', 'Principal251.act_assoc',
    'Principal251.singleton_sound', 'Principal251.Panel.sound.combine', 'Principal251.decode_sound',
    'Principal251.packed_range', 'Principal251.original_box', 'Principal251.Box.straddle',
    'Principal251.Box.upper', 'Principal251.range_from_endpoint', 'Principal251.Data.data_match',
    'Principal251.word_result', 'Principal251.real_prefix', 'Principal251.charge_one',
    'Principal251.decode_growth', 'Principal251.costs_sound', 'Principal251.packed_run',
    'Principal251.Panels.early', 'Principal251.Panels.late', 'Principal251.Panels.full',
    'Principal251.Panels.all', 'Principal251.prime_box', 'Principal251.signed_finish',
    'Principal251.closed_price', 'Principal251.sharp_bits', 'Principal251.coefficient_fails',
    'Principal251.Doubled.early', 'Principal251.Doubled.late', 'Principal251.Doubled.full',
    'Principal251.Doubled.all', 'Principal251.doubled_box', 'Principal251.signed_double',
    'Principal251.closed_double', 'Principal251.double_bits', 'Principal251.double_fails',
    'Principal251.count_standard', 'Principal251.count_pinned', 'Principal251.pinned_rotation',
    'Principal251.lower_standard', 'Principal251.lower_pinned', 'Principal251.Separated.not_fraction',
    'Principal251.denominator_standard', 'Principal251.denominator_pinned', 'Principal251.separated_zero',
    'Principal251.NoReturn.count', 'Principal251.packed_equality', 'Principal251.Isolated.gaps',
    'Principal251.Isolated.profile', 'Principal251.Isolated.maximum', 'Principal251.no_integer_between',
    'Principal251.maximum_from_signs', 'Principal251.Box.maximum', 'Principal251.narrower',
    'Principal251.twice_box', 'Principal251.exact_counts', 'Principal251.precise_box',
    'Principal251.standard_maximum', 'Principal251.pinned_maximum', 'Principal251.primitive_isolated',
    'Principal251.early_copy', 'Principal251.upper_profile', 'Principal251.ReturnCheck.which',
    'Principal251.ReturnCheck.bounds', 'Principal251.ReturnCheck.profiles', 'Principal251.Checked.bounds',
    'Principal251.long_box', 'Principal251.standard_bounds', 'Principal251.pinned_bounds',
    'Principal251.peak_counts', 'Principal251.price_room', 'Principal251.priced_distance',
    'Principal251.gap_from_price', 'Principal251.gap_closed', 'Principal251.gap_large',
    'Principal251.reached', 'Principal251.gap_closed_max', 'Principal251.gap_large_max',
    'Principal251.zero_iff', 'Principal251.pinned_return_iff', 'Principal251.SharpZero.saving',
    'Principal251.zero_closed', 'Principal251.standard_closed',
    'Projective251.size_pos', 'Projective251.length_pos', 'Projective251.Point.cancel',
    'Projective251.lift_multiple', 'Projective251.failure_point', 'Projective251.det_eval',
    'Projective251.det_sign', 'Projective251.det_zero', 'Projective251.height_mono',
    'Projective251.height_large', 'Projective251.step_error', 'Projective251.edge_error',
    'Projective251.unroll', 'Projective251.bits_step', 'Projective251.increment',
    'Projective251.reference_strict', 'Projective251.rise_bound', 'Projective251.scale_pos',
    'Projective251.short_step', 'Projective251.index_eval', 'Projective251.delta_eval',
    'Projective251.delta_positive', 'Projective251.full_three', 'Projective251.delta_height',
    'Projective251.denom_product', 'Projective251.edge_positive', 'Projective251.edge_height',
    'Projective251.product_margin', 'Projective251.half_integer', 'Projective251.exact_product',
    'Projective251.late_height', 'Projective251.Link.error', 'Projective251.Link.weak',
    'Projective251.Link.magnitude', 'Projective251.Link.word', 'Projective251.Link.product',
    'Projective251.cleared_four', 'Projective251.four_rows', 'Projective251.Frame.diff',
    'Projective251.Frame.regular', 'Projective251.Frame.extend', 'Projective251.sameRatio.positive',
    'Projective251.make_frame', 'Projective251.dyadic_forced', 'Projective251.dyadic_price',
    'Projective251.Frame.coeff_eval', 'Projective251.Frame.high_cost', 'Projective251.ref_limits',
    'Projective251.basic_price', 'Projective251.Point.close', 'Projective251.Point.bound',
    'Projective251.Frame.price', 'Projective251.Frame.impossible', 'Projective251.ref_grid',
    'Projective251.witness_grid', 'Projective251.start_frame', 'Projective251.Tracked.ratio',
    'Projective251.Tracked.weak', 'Projective251.Tracked.around', 'Projective251.Tracked.no_increase',
    'Projective251.Tracked.constant', 'Projective251.unedited_near', 'Projective251.Tracked.limit',
    'Projective251.Tracked.excludes', 'Projective251.positive_exit', 'Projective251.size_bound',
    'Projective251.cap_bound', 'Projective251.band_budget', 'Projective251.inner_shift',
    'Projective251.outer_shift', 'Projective251.grid_blocks', 'Projective251.rational_stop',
    'Projective251.positive_irrational', 'Projective251.pinned_band_iff', 'Projective251.span_word',
    'Projective251.span_odd', 'Projective251.span_pos', 'Projective251.short_word',
    'Projective251.shifted_word', 'Projective251.odd_cancel_power', 'Projective251.Frame.preserves',
    'Projective251.remote_eq', 'Projective251.power_demand', 'Projective251.frame_demand',
    'Projective251.distant_error', 'Projective251.distant_main', 'Projective251.distant_bound',
    'Projective251.duration', 'Projective251.Strip.weak', 'Projective251.Strip.ratio',
    'Projective251.Strip.around', 'Projective251.Strip.follow', 'Projective251.Strip.reach',
    'Projective251.Strip.equal_step', 'Projective251.Strip.frozen', 'Projective251.frozen_window',
    'Projective251.independent.ne', 'Projective251.coefficients', 'Projective251.even_round',
    'Projective251.rounded_linear', 'Projective251.parity_cover', 'Projective251.half_pos',
    'Projective251.height_four', 'Projective251.narrow.price', 'Projective251.Net.translate',
    'Projective251.Net.observed', 'Projective251.residue_choice', 'Projective251.rational_mesh',
    'Projective251.approximation', 'Projective251.GridApprox.reduced', 'Projective251.GridApprox.tracks',
    'Projective251.wide_length', 'Projective251.GridApprox.move', 'Projective251.GridApprox.circle',
    'Projective251.sweeping', 'Projective251.tracking_exit', 'Projective251.blocked_center',
    'Projective251.sweep_iff', 'Projective251.remainder_eval', 'Projective251.small.narrow',
    'Projective251.tested.net', 'Projective251.tested.sweep', 'Projective251.survey_interval',
    'Projective251.sufficient', 'Projective251.Residue.advance', 'Projective251.combination_valid',
    'Projective251.area_step', 'Projective251.area_change', 'Projective251.extract_pair',
    'Projective251.tracked_error', 'Projective251.expense_at_end', 'Projective251.long_strip_price',
    'Projective251.mod_injective', 'Projective251.grid_bounds', 'Projective251.arc_count',
    'Projective251.arc_sum_nat', 'Projective251.arc_sum', 'Projective251.arc_shift',
    'Projective251.arc_back', 'Projective251.Dense.up', 'Projective251.Dense.down',
    'Projective251.int_length', 'Projective251.Dense.ceiling', 'Projective251.Dense.floor',
    'Projective251.precise.horizontal', 'Projective251.precise.vertical', 'Projective251.Precision.dense',
    'Projective251.halfLength_eq', 'Projective251.margin_bound', 'Projective251.mesh_cost',
    'Projective251.sample_range', 'Projective251.normalized_rate', 'Projective251.rotation_image',
    'Projective251.arc_integer', 'Projective251.adjusted_arc', 'Projective251.exact_mesh',
    'Projective251.centered_shift', 'Projective251.larger_arc', 'Projective251.smaller_arc',
    'Projective251.block_upper', 'Projective251.block_lower', 'Projective251.extent_nonneg',
    'Projective251.visit_shift', 'Projective251.visit_split', 'Projective251.block_list',
    'Projective251.certified.slope', 'Projective251.product_expectation', 'Projective251.Decomposition.rate',
    'Projective251.samples_eq', 'Projective251.parity_estimate', 'Projective251.RateChecks.uniform',
    'Projective251.RateChecks.both', 'Projective251.pair_divisor', 'Projective251.adjacent_main',
    'Projective251.adjacent_cost', 'Projective251.Strip.sharp', 'Projective251.Strip.sharp_equal',
    'Projective251.Strip.sharp_constant',
    'Interval251.radial', 'Interval251.same_fraction', 'Interval251.hit_multiple',
    'Interval251.sharp_error', 'Interval251.bits_odd', 'Interval251.term_scale',
    'Interval251.hit_terminal', 'Interval251.terminal_integer', 'Interval251.support_iff',
    'Interval251.same_low', 'Interval251.high_orders', 'Interval251.marker_radius',
    'Interval251.band_strict', 'Interval251.one_denominator', 'Interval251.real_packet',
    'Interval251.node_apart', 'Interval251.denom_nodes', 'Interval251.from_markers',
    'Interval251.from_masks', 'Interval251.multiple_cost', 'Interval251.through_denoms',
    'Interval251.choose_step', 'Interval251.Threshold.lower', 'Interval251.small_denoms',
    'Interval251.large_denoms', 'Interval251.packet_max', 'Interval251.many_packet_le',
    'Interval251.active_packet', 'Interval251.away_count', 'Interval251.binomial_point',
    'Interval251.ratio_check', 'Interval251.ratio_threshold', 'Interval251.exact_ratio_cap',
    'Interval251.ratio_support', 'Interval251.short_error', 'Interval251.common_marker',
    'Interval251.under_same_odd', 'Interval251.one_progression', 'Interval251.ClosePoint.quarter',
    'Interval251.ClosePoint.later', 'Interval251.ClosePoint.agree', 'Interval251.ClosePoint.shrink',
    'Interval251.ClosePoint.different', 'Interval251.good_run', 'Interval251.back_clear',
    'Interval251.back_difference', 'Interval251.growth', 'Interval251.remainder',
    'Interval251.unshifted', 'Interval251.visible', 'Interval251.close_from_hit',
    'Interval251.all_estimate', 'Interval251.simultaneous_ranges', 'Interval251.whole_block',
    'Interval251.get_run', 'Interval251.polynomial_cost', 'Interval251.good_blank',
    'Interval251.period_in_interval', 'Interval251.lower_band_cost', 'Interval251.period_obstruction',
    'Interval251.blank_irrational', 'Interval251.blank_iff', 'Interval251.pinned_origin',
    'Interval251.pinned_blank_iff', 'Interval251.pinned_bands_iff', 'Interval251.tail_two',
    'Interval251.finite_below', 'Interval251.tail_finite', 'Interval251.finite_one',
    'Interval251.atBand.large', 'Interval251.atBand.small', 'Interval251.error_at_marker',
    'Interval251.signed_gap', 'Interval251.make_exception', 'Interval251.band_nonempty',
    'Interval251.near_growth', 'Interval251.potential_double', 'Interval251.potential_lower',
    'Interval251.potential_upper', 'Interval251.doubling_bound', 'Interval251.heightBudget_pos',
    'Interval251.exception_count', 'Interval251.original_length', 'Interval251.exact_cost',
    'Interval251.exact_forced', 'Interval251.empty_exact', 'Interval251.sparse_ranges',
    'Interval251.atBand.ratio', 'Interval251.sparse_band', 'Interval251.sparse_upper',
    'Interval251.wide_growth', 'Interval251.band_endpoints', 'Interval251.in_band',
    'Interval251.ordered', 'Interval251.edited_bound', 'Interval251.affordable',
    'Interval251.block_length', 'Interval251.within.member', 'Interval251.clean_block',
    'Interval251.good_block', 'Interval251.miss_multiples', 'Interval251.gap_lower',
    'Interval251.gap_upper', 'Interval251.closed_gap', 'Interval251.measured_gap',
    'Interval251.index_bound', 'Interval251.fourfold', 'Interval251.terminal_ceiling',
    'Interval251.height_change', 'Interval251.separated', 'Interval251.adjacent',
    'Interval251.denominator_of_rational', 'Interval251.forced_equal', 'Interval251.ordinary_rational',
    'Interval251.forced_period', 'Interval251.rational_gap', 'Interval251.rational_pair',
    'Interval251.ordinary_widths', 'Interval251.unbounded_pair', 'Interval251.pinned_pair_iff',
    'Interval251.pinned_bandgap_iff', 'Interval251.paired_closed', 'Interval251.paired_measured',
    'Interval251.finite_slack', 'Interval251.from_empty', 'Interval251.transfer_near',
    'Interval251.close_cost', 'Interval251.close_forced', 'Interval251.gap_avoids',
    'Interval251.no_gap_witness', 'Interval251.next_width', 'Interval251.transfer_gap',
    'Interval251.pair_step', 'Interval251.pair_later', 'Interval251.cutoff_mono',
    'Interval251.cutoff_twice', 'Interval251.record_bound', 'Interval251.record_spec',
    'Interval251.record_lower', 'Interval251.record_mono', 'Interval251.record_denominator',
    'Interval251.record_exact', 'Interval251.gap_less', 'Interval251.record_iff',
    'Interval251.from_later', 'Interval251.small_absolute', 'Interval251.witness_exists',
    'Interval251.Witness.tiny', 'Interval251.Witness.same', 'Interval251.jump_law',
    'Interval251.late_cutoff', 'Interval251.pinned_record_iff', 'Interval251.rising_full',
    'Interval251.full_rising', 'Interval251.pinned_full_iff', 'Interval251.exact_limit',
    'Interval251.dichotomy', 'Interval251.cheap_height', 'Interval251.descend_grid',
    'Interval251.block_avoids', 'Interval251.block_clearance', 'Interval251.cover_rows',
    'Interval251.Survey.row', 'Interval251.row_size', 'Interval251.SurveyRow.excludes',
    'Interval251.precise_hit', 'Interval251.Survey.excludes', 'Interval251.Survey.few',
    'Interval251.Survey.full_gap', 'Interval251.Survey.full_record', 'Interval251.SurveyRow.later',
    'Interval251.Survey.last', 'Interval251.Survey.floor', 'Interval251.Survey.clearance',
    'Interval251.Survey.denominator',
    'Average251.first_sep', 'Average251.packed', 'Average251.clip_gain',
    'Average251.cost_gain', 'Average251.clock_bound', 'Average251.total',
    'Average251.average_le', 'Average251.separated_sum', 'Average251.has_charge',
    'Average251.cover_weight', 'Average251.start_total', 'Average251.cap_ceiling',
    'Average251.finite_half', 'Average251.prefix_half', 'Average251.prefix_high',
    'Average251.boost_total', 'Average251.cost_total', 'Average251.linear_total',
    'Average251.paid_card', 'Average251.more_kept', 'Average251.step_price',
    'Average251.cost_progress', 'Average251.budget_floor', 'Average251.keep_many',
    'Average251.walk_segment', 'Average251.four_keeps', 'Average251.suffix_bound',
    'Average251.gap_expansion', 'Average251.lower_fee', 'Average251.distance_to_aim',
    'Average251.close_aim', 'Average251.least_clears', 'Average251.clear_node_iff',
    'Average251.node_core', 'Average251.core_divides', 'Average251.same_core',
    'Average251.cleared_equal', 'Average251.cleared_product', 'Average251.clean_power',
    'Average251.clears.far', 'Average251.per_prefix', 'Average251.kept_inter',
    'Average251.kept_family', 'Average251.part_three', 'Average251.part_two',
    'Average251.keep_cut', 'Average251.early_size', 'Average251.late_size',
    'Average251.roof_sum', 'Average251.collect', 'Average251.reaches',
    'Average251.unfinished', 'Average251.one_row', 'Average251.payment',
    'Average251.separated_power', 'Average251.farey_apart', 'Average251.same_apart',
    'Average251.narrow_apart', 'Average251.node_error', 'Average251.final_error',
    'Average251.final_agree', 'Average251.horizon_cap', 'Average251.near_fresh',
    'Average251.two_fresh', 'Average251.strip_agree', 'Average251.routes',
    'Average251.route_agree', 'Average251.few_agree', 'Average251.two_parts',
    'Average251.real_dist', 'Average251.guard_excludes', 'Average251.ends',
    'Average251.light_strip', 'Average251.past_twos', 'Average251.large_core',
    'Average251.match_block', 'Average251.count_groups', 'Average251.ceiling_grid',
    'Average251.exp_cost', 'Average251.single_block', 'Average251.address_count',
    'Average251.light_rate', 'Average251.high_cost_rate', 'Average251.light_heavy',
    'Average251.low_range', 'Average251.middle_range', 'Average251.upper_range',
    'Average251.decay_step', 'Average251.decay_seed', 'Average251.middle_seed',
    'Average251.upper_seed', 'Average251.sum_decay', 'Average251.middle_compare',
    'Average251.upper_compare', 'Average251.bin_lower', 'Average251.cost_by_band',
    'Average251.due_small', 'Average251.due_middle', 'Average251.due_large',
    'Average251.expense_room', 'Average251.due_tail', 'Average251.reciprocal_sum',
    'Average251.uniform_average', 'Average251.scaled_aim', 'Average251.bounded_gone',
    'Average251.many_error', 'Average251.final_cut', 'Average251.all_first_grow',
    'Average251.tail_only', 'Average251.decay_below', 'Average251.uniform_of_irrational',
    'Average251.rational_cost', 'Average251.uniform_iff', 'Average251.pinned_average_iff',
    'Average251.anchor_exists', 'Average251.block_tail', 'Average251.near_anchor',
    'Average251.far_below', 'Average251.anchor_kept', 'Average251.anchor_denominator',
    'Average251.anchor_agree', 'Average251.locked_row', 'Average251.locked_light',
    'Average251.locked_range', 'Average251.sub_due', 'Average251.charge_locked',
    'Average251.second_seed', 'Average251.restricted_tail', 'Average251.reserved_total',
    'Average251.reserved_reciprocal', 'Average251.per_mask', 'Average251.reserved_upper',
    'Average251.closed_average', 'Average251.empty_cost', 'Average251.reserved_iff',
    'Average251.pinned_reserved_iff', 'Average251.closed_unedited', 'Average251.shifted_walk',
    'Average251.complete_walk', 'Average251.measured_ceiling', 'Average251.free_slot',
    'Average251.clear_before', 'Average251.no_near_marker', 'Average251.sparse_infinite',
    'Average251.sparse_finite', 'Average251.all_suffixes', 'Average251.every_hit_expensive',
    'Average251.exponential_individual', 'Average251.individual',
    'Carry251.one_third', 'Carry251.block_near', 'Carry251.failed',
    'Carry251.Approx.narrow', 'Carry251.Approx.same', 'Carry251.Approx.incompatible',
    'Carry251.good_scales', 'Carry251.factor_bounds', 'Carry251.divides_factor',
    'Carry251.Admissible.fermat', 'Carry251.Admissible.coeff_bounds', 'Carry251.square_le',
    'Carry251.Admissible.coeff_small', 'Carry251.read_margin', 'Carry251.read_odd',
    'Carry251.read_even', 'Carry251.Admissible.coeff_linear', 'Carry251.Admissible.tail_bound',
    'Carry251.Admissible.precision', 'Carry251.Admissible.approximate', 'Carry251.shift_real',
    'Carry251.Admissible.detect', 'Carry251.Admissible.reference', 'Carry251.any_of_full',
    'Carry251.all_moduli', 'Carry251.row_absent', 'Carry251.single_iff',
    'Carry251.full_iff', 'Carry251.nearby_sixth', 'Carry251.four_points',
    'Carry251.four_multiples', 'Carry251.bound_preimage', 'Carry251.four_count',
    'Carry251.many_multipliers', 'Carry251.Scale.limit', 'Carry251.Scale.safe',
    'Carry251.terminal_small', 'Carry251.gap_small', 'Carry251.Scale.gap_precision',
    'Carry251.radix_pos', 'Carry251.Scale.close', 'Carry251.read_value',
    'Carry251.Scale.odd', 'Carry251.Scale.grid', 'Carry251.remainder_bound',
    'Carry251.word_step', 'Carry251.score_eq', 'Carry251.score_bound',
    'Carry251.Scale.small_target', 'Carry251.Scale.carry_bound', 'Carry251.Scale.zero_iff',
    'Carry251.Scale.match_iff', 'Carry251.menu_size', 'Carry251.row_size',
    'Carry251.Window.right', 'Carry251.previous', 'Carry251.Scale.active',
    'Carry251.Scale.partition', 'Carry251.Scale.observed_sum', 'Carry251.Scale.upper',
    'Carry251.Scale.gain', 'Carry251.base_positive', 'Carry251.Scale.no_missing',
    'Carry251.Scale.saturated', 'Carry251.cleared_factor', 'Carry251.rational_saturation',
    'Carry251.basic_scale', 'Carry251.strong_law', 'Carry251.gain_drops',
    'Carry251.drop_iff', 'Carry251.gain_iff', 'Carry251.protect',
    'Carry251.Protected.separation', 'Carry251.Protected.at_rank', 'Carry251.Protected.next_visit',
    'Carry251.protected_word', 'Carry251.whole_range', 'Carry251.certified_gain',
    'Carry251.certified_drop', 'Carry251.total_observed', 'Carry251.choose_one',
    'Carry251.Scale.at_grid', 'Carry251.Gain.strict', 'Carry251.certified_strict',
    'Carry251.strict_iff', 'Carry251.swap_strips', 'Carry251.cut_complement',
    'Carry251.cut_step', 'Carry251.cut_bound', 'Carry251.read_sides',
    'Carry251.odd_cut', 'Carry251.count_cut', 'Carry251.HalfStep.side',
    'Carry251.HalfStep.balance', 'Carry251.half_crossing', 'Carry251.half_step',
    'Carry251.positive_error', 'Carry251.transfer_error', 'Carry251.travel',
    'Carry251.anchor_numbers', 'Carry251.anchor_scale', 'Carry251.shift_cost',
    'Carry251.protected_lower', 'Carry251.protected_upper', 'Carry251.combine_errors',
    'Carry251.travel_half', 'Carry251.location', 'Carry251.common_window',
    'Carry251.sum_twins', 'Carry251.total_copies', 'Carry251.regroup',
    'Carry251.copy_squares', 'Carry251.copy_square', 'Carry251.small_values',
    'Carry251.gaps_total', 'Carry251.endpoint_sum', 'Carry251.Window.total_limit',
    'Carry251.small_total', 'Carry251.Window.many_twins', 'Carry251.Window.weight',
    'Carry251.early_total', 'Carry251.Window.boundary', 'Carry251.Level.point',
    'Carry251.deviation_sum', 'Carry251.boundary_sum', 'Carry251.Level.deviation',
    'Carry251.Level.within', 'Carry251.half_ratio', 'Carry251.certified_half',
    'Collision251.distinct', 'Collision251.bin_gap', 'Collision251.close_pair',
    'Collision251.crosses', 'Collision251.translate', 'Collision251.linear',
    'Collision251.irrational_visits', 'Collision251.grid_lower', 'Collision251.misses',
    'Collision251.orbit_iff', 'Collision251.word_pre', 'Collision251.word_tail',
    'Collision251.orbit_tail', 'Collision251.word_diff', 'Collision251.width_lower',
    'Collision251.width_upper', 'Collision251.local_tail', 'Collision251.difference_bound',
    'Collision251.window_error', 'Collision251.detect', 'Collision251.certify',
    'Collision251.reduce', 'Collision251.finite_iff', 'Collision251.late_hit_bound',
    'Collision251.short_test', 'Collision251.defect_identity', 'Collision251.append_defect',
    'Collision251.match_diff', 'Collision251.match_denominator', 'Collision251.same_den',
    'Collision251.exact_mod', 'Collision251.full_mod', 'Collision251.angular_identity',
    'Collision251.realized_residue', 'Collision251.exact_residue', 'Collision251.triple_match',
    'Collision251.index_pos', 'Collision251.size_interval', 'Collision251.amplify',
    'Collision251.narrow_visits', 'Collision251.bring_inside', 'Collision251.narrow_word',
    'Collision251.from_word', 'Collision251.upper_order', 'Collision251.interval_iff',
    'Collision251.three_primes_iff', 'Collision251.read_sample', 'Collision251.prefix_sample',
    'Collision251.table_residue', 'Collision251.table_distance', 'Collision251.Lucas.binary_cast',
    'Collision251.Lucas.certified', 'Collision251.no_prime', 'Collision251.next_prime',
    'Collision251.prepend', 'Collision251.Trail.occurs', 'Collision251.word_split',
    'Collision251.Trail.span', 'Collision251.Span.join', 'Collision251.Lucas.prime2027',
    'Collision251.Lucas.prime36523', 'Collision251.Lucas.prime1689497', 'Collision251.Lucas.prime2038745113',
    'Collision251.Lucas.prime1000000029292288229', 'Collision251.Lucas.prime1000000045724503249', 'Collision251.InnerLeft.run0',
    'Collision251.Lucas.prime920000000000000119', 'Collision251.Lucas.prime37663', 'Collision251.Lucas.prime218839',
    'Collision251.Lucas.prime2052343', 'Collision251.Lucas.prime44515007', 'Collision251.Lucas.prime7309460849',
    'Collision251.Lucas.prime38017032743777', 'Collision251.Lucas.prime1000000029292311227', 'Collision251.Lucas.prime1000000029292349201',
    'Collision251.Lucas.prime1000000029292378643', 'Collision251.ExtendA.run0', 'Collision251.ExtendB.run0',
    'Collision251.ExtendC.run0', 'Collision251.ExtendD.run0', 'Collision251.ExtendE.run0',
    'Collision251.ExtendF.run0', 'Collision251.ExtendG.run0', 'Collision251.ExtendH.run0',
    'Collision251.LongRun.union8', 'Collision251.count_ceiling', 'Collision251.InBand.rank',
    'Collision251.InnerRight.run0', 'Collision251.OuterLeft.run0', 'Collision251.OuterRight.run0',
    'Collision251.outer104', 'Collision251.outer105', 'Collision251.inner113',
    'Collision251.inner216', 'Collision251.inner220', 'Collision251.inner224',
    'Collision251.pair_bounds', 'Collision251.InBand.width_cases', 'Collision251.InBand.power_cases',
    'Collision251.safe_to_within', 'Collision251.short_occurrence', 'Collision251.outer_occurrence',
    'Collision251.root_lower', 'Collision251.label_ceiling', 'Collision251.word_ceiling',
    'Collision251.endpoint_ceiling', 'Collision251.UpperMultiple.detect', 'Collision251.UpperMultiple.exclude',
    'Collision251.long_occurrence', 'Collision251.denominator_split', 'Collision251.conventional_denominator',
    'Collision251.pinned_denominator',
    'LocalShift251.cancel_common', 'LocalShift251.accepted_pulse', 'LocalShift251.linear_regular',
    'LocalShift251.Regular.grows', 'LocalShift251.polynomial_cut', 'LocalShift251.den_pos',
    'LocalShift251.residual_identity', 'LocalShift251.Regular.loss', 'LocalShift251.Regular.near',
    'LocalShift251.Regular.certify', 'LocalShift251.Near.rigid', 'LocalShift251.Near.cross',
    'LocalShift251.relative_den', 'LocalShift251.lock', 'LocalShift251.overlap',
    'LocalShift251.den_grid', 'LocalShift251.Regular.period', 'LocalShift251.Regular.recurrence',
    'LocalShift251.no_unbounded', 'LocalShift251.Regular.absent', 'LocalShift251.Bands.denies',
    'LocalShift251.Regular.supply', 'LocalShift251.Regular.pinned', 'LocalShift251.pulse_iff',
    'LocalShift251.dyadic_pulse_iff', 'LocalShift251.mem_entries', 'LocalShift251.valid.bound',
    'LocalShift251.live_pulse', 'LocalShift251.empty_of_irrational', 'LocalShift251.census_iff',
    'LocalShift251.shift_identity', 'LocalShift251.exact_iff', 'LocalShift251.exact_implies_rational',
    'LocalShift251.Regular.exact_test', 'LocalShift251.clean_prefix', 'LocalShift251.dropped_run',
    'LocalShift251.interval_shift', 'LocalShift251.positive_difference', 'LocalShift251.shift_le',
    'LocalShift251.lookahead', 'LocalShift251.far_bound', 'LocalShift251.size_compare',
    'LocalShift251.step_of_grid', 'LocalShift251.positive_step', 'LocalShift251.total_step',
    'LocalShift251.excess_card', 'LocalShift251.step_valid', 'LocalShift251.average_step',
    'LocalShift251.few_missing', 'LocalShift251.full_failure', 'LocalShift251.exclusion',
    'LocalShift251.displacement_iff', 'LocalShift251.deficiency_iff', 'LocalShift251.Test.agree',
    'LocalShift251.Test.recover', 'LocalShift251.Test.residue', 'LocalShift251.Test.low',
    'LocalShift251.triangular', 'LocalShift251.mass_bound', 'LocalShift251.heavy_bound',
    'LocalShift251.test_identity', 'LocalShift251.test_of_shift', 'LocalShift251.test_exact',
    'LocalShift251.append_from', 'LocalShift251.entire_prefix', 'LocalShift251.recover_rest',
    'LocalShift251.Test.transfer', 'LocalShift251.first_test', 'LocalShift251.same_observation',
    'LocalShift251.live_fixed', 'LocalShift251.Frequent.supply', 'LocalShift251.shift_three_forward',
    'LocalShift251.shift_three_iff', 'LocalShift251.restored', 'LocalShift251.request_iff',
    'LocalShift251.request_both', 'LocalShift251.odd_clearance', 'LocalShift251.add_anchor',
    'LocalShift251.subtract_counts', 'LocalShift251.orders_pulse', 'LocalShift251.observe_differences',
    'LocalShift251.adjacent_dyadic', 'LocalShift251.later_integer', 'LocalShift251.NoReturn.forbid',
    'LocalShift251.NoReturn.period', 'LocalShift251.billion_period', 'LocalShift251.separate',
    'LocalShift251.apart_of_interval', 'LocalShift251.separated_codes', 'LocalShift251.multiply_front',
    'LocalShift251.NoReturn.masks', 'LocalShift251.billion_masks', 'LocalShift251.rounded',
    'LocalShift251.acc_bound', 'LocalShift251.acc_limb', 'LocalShift251.from_codes',
    'LocalShift251.lower_rank', 'LocalShift251.window_consequence',
    'Peak251.read_eq', 'Peak251.final_symbols', 'Peak251.support',
    'Peak251.consecutive_bound', 'Peak251.extend_num', 'Peak251.kept_odd',
    'Peak251.unedited_odd', 'Peak251.pair_code', 'Peak251.even_delta',
    'Peak251.witness_signal', 'Peak251.factor_pos', 'Peak251.factor_bound',
    'Peak251.scalar_identity', 'Peak251.tail_small', 'Peak251.close_of_signal',
    'Peak251.signal_of_exact', 'Peak251.locked', 'Peak251.Close.rigid',
    'Peak251.scale_criterion', 'Peak251.scale_even', 'Peak251.signal_period',
    'Peak251.no_chain', 'Peak251.irrational_gaps', 'Peak251.periodic_no_gaps',
    'Peak251.rational_no_gaps', 'Peak251.gap_test', 'Peak251.pinned_signal',
    'Peak251.pinned_pair', 'Peak251.wanted_odd', 'Peak251.parity_lift',
    'Peak251.Pair.residue', 'Peak251.quotient_identity', 'Peak251.quotient_bound',
    'Peak251.quotient_near', 'Peak251.hits_pos', 'Peak251.matching_hit',
    'Peak251.row_sum', 'Peak251.population_lower', 'Peak251.supplied_gap_test',
    'Peak251.common_code', 'Peak251.population_upper', 'Peak251.compose_fills',
    'Peak251.terminal_odd', 'Peak251.residual', 'Peak251.mesh_transfer',
    'Peak251.lifted', 'Peak251.Cover.all_odd', 'Peak251.exact_odd_run',
    'Peak251.early_phase', 'Peak251.phase_identity', 'Peak251.phase_iff',
    'Peak251.phase_zero', 'Peak251.reference_lower', 'Peak251.at_zero',
    'Peak251.forced_atom', 'Peak251.no_pairs_of_irrational', 'Peak251.pair_iff',
    'Peak251.censored_period', 'Peak251.dichotomy',
    'Info251.window_exact', 'Info251.gate_forced', 'Info251.nearby_integer',
    'Info251.eventually_missed', 'Info251.pinned_rejection', 'Info251.width_count',
    'Info251.modular_fiber', 'Info251.Gate.translate', 'Info251.Gate.suffix',
    'Info251.Gate.prefix', 'Info251.center_weight', 'Info251.count_center',
    'Info251.column_product', 'Info251.ordered_insert', 'Info251.lower_separation',
    'Info251.upper_separation', 'Info251.disjoint_gate', 'Info251.Checked.crop',
    'Info251.Checked.recenter', 'Info251.slice_placed', 'Info251.Fits.relative',
    'Info251.recentered_insert', 'Info251.insertion_spacing', 'Info251.separated_count',
    'Info251.unsupported_count', 'Info251.joined_exact', 'Info251.joined_iff',
    'Info251.collapse_steps', 'Info251.collapse_residue', 'Info251.collapse_in_gap',
    'Info251.Reduced.dvd_criterion', 'Info251.collapse_integer', 'Info251.period_returns',
    'Info251.Reduced.later', 'Info251.integer_extension', 'Info251.gap_extension',
    'Info251.rational_tail', 'Info251.stable_denominator', 'Info251.collapse_bound',
    'Info251.code_exact', 'Info251.exact_pass', 'Info251.pass_close',
    'Info251.integer_isolation', 'Info251.center_isolation', 'Info251.scale_small',
    'Info251.pass_bounds', 'Info251.exact_collapse', 'Info251.slow_step',
    'Info251.close_return', 'Info251.Returns.exact', 'Info251.return_law',
    'Info251.pinned_returns', 'Info251.between_not_prime', 'Info251.gap_return_law',
    'Info251.gap_pinned', 'Info251.common_run', 'Info251.length_congruence',
    'Info251.double_count', 'Info251.punctured_average', 'Info251.chosen_sieve',
    'Info251.pin_coordinate', 'Info251.selected_screen', 'Info251.literal_exact',
    'Info251.literal_threshold',
    'Limit251.lower_sign', 'Limit251.upper_sign', 'Limit251.boost_gain',
    'Limit251.left_anti', 'Limit251.right_mono', 'Limit251.psi_rule',
    'Limit251.psi_sharp', 'Limit251.full_gain', 'Limit251.vertex',
    'Limit251.whole', 'Limit251.area_gain', 'Limit251.finite_grid',
    'Limit251.lattice_cover', 'Limit251.majorize_sum', 'Limit251.lattice_bound',
    'Limit251.exp_total', 'Limit251.cutoff', 'Limit251.lattice_weight',
    'Limit251.branch', 'Limit251.earlier_cost', 'Limit251.old_branch',
    'Limit251.cut_spacing', 'Limit251.cut_bound', 'Limit251.near_double',
    'Limit251.arbitrarily_far', 'Limit251.five', 'Limit251.normalized_word',
    'Limit251.trunc_identity', 'Limit251.cut_error', 'Limit251.original_near',
    'Limit251.common_point', 'Limit251.translation', 'Limit251.zero_shift',
    'Limit251.eventual_five', 'Limit251.Sized.height', 'Limit251.Sized.empty',
    'Limit251.empty_five', 'Limit251.forcing', 'Limit251.amplified_lower',
    'Limit251.repeated_zero', 'Limit251.amplified_iff', 'Limit251.exact_target',
    'Limit251.odd_cancel', 'Limit251.collapse', 'Limit251.shift_family',
    'Limit251.marked', 'Limit251.one_order', 'Limit251.order_budget',
    'Limit251.decide_omit', 'Limit251.merge_at', 'Limit251.coalesce',
    'Limit251.Path.align', 'Limit251.Path.positive', 'Limit251.sparse_sufficient',
    'Limit251.witness_target', 'Limit251.loss_at', 'Limit251.loss_ratio',
    'Limit251.budget_ratio', 'Limit251.partition_step', 'Limit251.partition_product',
    'Limit251.loss_product', 'Limit251.half_product', 'Limit251.eval_gap',
    'Limit251.horner_eval', 'Limit251.switch_prefix', 'Limit251.two_choices',
    'Zero251.front_zero', 'Zero251.jumped', 'Zero251.front_cap',
    'Zero251.front_min', 'Zero251.Safe.near', 'Zero251.Safe.no_far',
    'Zero251.same_letter', 'Zero251.Safe.prefix_bound', 'Zero251.Safe.level_size',
    'Zero251.Safe.small_tail', 'Zero251.Safe.reserve', 'Zero251.Safe.abundant',
    'Zero251.sufficient', 'Zero251.pinned', 'Zero251.single_limit',
    'Zero251.uniform_margin', 'Zero251.eventually_small', 'Zero251.eventually_safe',
    'Zero251.zero_iff', 'Zero251.pinned_iff', 'Zero251.exact_check',
    'Zero251.count_eq', 'Zero251.finite_criterion', 'Zero251.exact_target',
    'Zero251.scaled_cut', 'Zero251.forced_window', 'Zero251.strip_excludes',
    'Zero251.simultaneous', 'Zero251.no_hits', 'Zero251.state_step',
    'Zero251.state_error', 'Zero251.path_bounds', 'Zero251.gap_step',
    'Zero251.price_budget', 'Zero251.Table.step', 'Zero251.Table.prefix',
    'Zero251.Table.total', 'Zero251.Table.bound', 'Zero251.Table.miss',
    'Zero251.Table.none', 'Zero251.forced_empty', 'Zero251.pressure_pinned',
    'Zero251.far_next', 'Zero251.far_end', 'Zero251.escape_table',
    'Zero251.ceiling_strict', 'Zero251.ceiling_bound', 'Zero251.escape_start',
    'Zero251.pressure_necessary', 'Zero251.pressure_iff', 'Zero251.hit_time',
    'Zero251.Table.moving', 'Zero251.Table.moving_zero', 'Zero251.gauge_step',
    'Zero251.sharp_odds', 'Zero251.weight_pos', 'Zero251.child_compare',
    'Zero251.weighted_tree', 'Zero251.same_suffix', 'Zero251.terminal_gauge',
    'Zero251.interval_mass', 'Zero251.every_front', 'Zero251.removal',
    'Zero251.small_late', 'Zero251.order_margin', 'Zero251.orders_disappear',
    'Zero251.sample_height', 'Zero251.first_weight', 'Zero251.eventual_height',
    'Zero251.center_pos', 'Zero251.center_upper', 'Zero251.center_limit',
    'Zero251.first_point', 'Zero251.forced_weight', 'Zero251.weighted_iff',
    'Zero251.weight_target',
    'Erase251.Valid.ge_gap', 'Erase251.clean_run', 'Erase251.order_inj',
    'Erase251.separate', 'Erase251.signed_price', 'Erase251.Valid.charge_le',
    'Erase251.recover', 'Erase251.Valid.message_cost', 'Erase251.unary_unique',
    'Erase251.shared_target', 'Erase251.closed_bound', 'Erase251.actual_walk',
    'Erase251.unconditional_closed', 'Erase251.unconditional_actual', 'Erase251.outputs',
    'Erase251.large_class', 'Erase251.unique_masks', 'Erase251.run_power',
    'Erase251.joint_cost', 'Erase251.dual_finite', 'Erase251.dual_rate',
    'Erase251.sparse_pinned', 'Erase251.append_pivot', 'Erase251.separated_minor',
    'Erase251.mask_minor', 'Erase251.image_vol', 'Erase251.boxes',
    'Erase251.pivot_count',
    'Thin251.interruption_bound', 'Thin251.Schedule.advance', 'Thin251.Schedule.near',
    'Thin251.Schedule.label_log', 'Thin251.Schedule.sum_cost', 'Thin251.allowance_le',
    'Thin251.Schedule.stability', 'Thin251.Schedule.grid_stability', 'Thin251.critical',
    'Thin251.critical_pinned', 'Thin251.change', 'Thin251.adjacent',
    'Thin251.total_energy', 'Thin251.weighted_blocks', 'Thin251.few_choices',
    'Thin251.banded_energy', 'Thin251.centered_energy', 'Thin251.choose_centered',
    'Thin251.fresh_product', 'Thin251.riesz_count', 'Thin251.bad_times',
    'Thin251.assemble', 'Thin251.greedy_step', 'Thin251.accumulate',
    'Report251.keep_pair', 'Report251.Scheme.corrected', 'Report251.Scheme.matching',
    'Report251.overlap_decay', 'Report251.degree_test', 'Report251.point_recovery',
    'Report251.mask_loss', 'Report251.product_correction', 'Report251.price_exact',
    'Report251.uniform_marginals', 'Report251.Exact.cylinder', 'Report251.Exact.observation',
    'Report251.unit_remainder', 'Report251.factorial_layer', 'Report251.upper_mean',
    'Report251.excludes_support', 'Report251.Code.choices', 'Report251.dyadic_deficit',
    'Report251.RecordTest.necessary', 'Report251.reports_pinned',
    'Bridge251.weighted_extension', 'Bridge251.exact_marginal',
    'Bridge251.positive_lift', 'Bridge251.repeated', 'Bridge251.phase_factors',
    'Bridge251.step_filter', 'Bridge251.weighted_branches', 'Bridge251.trim_bound',
    'Bridge251.path_law', 'Bridge251.score_obstruction', 'Bridge251.common_multiplier',
    'Bridge251.few_positions', 'Bridge251.Sample.compare', 'Bridge251.positions_pinned',
    'Exit251.finite_code', 'Exit251.pinned', 'Exit251.gap_unique',
    'Exit251.excess_to_count', 'Exit251.trials_pinned', 'Exit251.end_test',
    'Exit251.rational_case', 'Exit251.settles', 'Exit251.carry_integral',
    'Semi251.Bands.bound', 'Semi251.Layout.read', 'Semi251.criterion',
    'Semi251.prime_pinned', 'Semi251.Sample.word', 'Semi251.folded_read',
    'Semi251.signed_risk', 'Semi251.residue_required', 'Semi251.ten_groups',
    'Phase251.finite_comparison', 'Phase251.phase_pinned', 'Phase251.signal_lower',
    'Phase251.clock_identity', 'Phase251.sparse_error', 'Phase251.Model.extend_left',
    'Density251.tilted_count', 'Density251.signed_projection', 'Density251.mixture',
    'Density251.local_mean', 'Density251.coded_mass', 'Density251.frequency',
    'Joint251.bounded_law', 'Joint251.local_barrier', 'Joint251.endpoint_test',
    'Joint251.packet_exclusion', 'Joint251.partial_square', 'Joint251.aggregate_pinned',
    'Hankel251.compensated_slope', 'Hankel251.unhit_bound',
)
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def require(test, message):
    if not test:
        raise RuntimeError(message)


def collect(root):
    modules = {}
    for study in STUDIES:
        base = root / study / 'lean'
        files = sorted(base.rglob('*.lean'))
        require(files, f'No Lean sources in {base}')
        for file in files:
            name = '.'.join(file.relative_to(base).with_suffix('').parts)
            require(name not in modules, f'Duplicate module {name}')
            modules[name] = (file, base)
    return modules


def audit(log):
    reports = {}
    for line in log.splitlines():
        clean = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
        if clean:
            reports[clean.group(1)] = set()
            continue
        if 'depends on axioms' not in line:
            continue
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        require(match, f'Unexpected axiom report {line}')
        name, raw = match.groups()
        found = set(raw.split(', ')) if raw else set()
        require(found <= ALLOWED, f'{name} uses {sorted(found - ALLOWED)}')
        reports[name] = found
    return reports


def build(root, fc, tmp):
    def run(*cmd):
        return subprocess.check_output(cmd, cwd=fc, text=True).strip()

    require(run('git', 'rev-parse', 'HEAD') == REV, 'Unexpected formal-conjectures revision')
    version = run('lean', '--version')
    require('4.33.1' in version, 'Use Lean 4.33.1')
    print(version, flush=True)
    obj = tmp / 'objects'
    obj.mkdir()
    built = (fc / '.lake/build/lib/lean').resolve()
    for name in ('FormalConjecturesForMathlib', 'FormalConjecturesUtil'):
        require((built / (name + '.olean')).is_file(), 'First run lake build FormalConjecturesUtil')
        for src in built.glob(name + '*'):
            if src.is_file():
                shutil.copyfile(src, obj / src.name)
            else:
                shutil.copytree(src, obj / src.name)
    lean_lib = (Path(run('lean', '--print-prefix')) / 'lib/lean').resolve()
    deps = [(fc / s).resolve() for s in run('lake', 'env', 'printenv', 'LEAN_PATH').split(os.pathsep) if s]
    deps = [s for s in deps if s != built and
            ((fc / '.lake/packages').resolve() in s.parents or s == lean_lib)]
    require(deps, 'No Lake dependencies found')
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [obj] + deps)))
    modules = collect(root)
    count = len(modules)
    group = tmp / 'AllStudies.lean'
    group.write_text(''.join(f'import {name}\n' for name in sorted(modules))
                     + '\n/-! Joint import and axiom check. -/\n'
                     + ''.join(f'#print axioms {name}\n' for name in PRINCIPAL))
    statement = Path(TARGET.replace('.', '/') + '.lean')
    src = tmp / statement
    src.parent.mkdir(parents=True)
    src.write_bytes(subprocess.check_output(['git', 'show', REV + ':' + statement.as_posix()], cwd=fc))
    modules[TARGET] = (src, tmp)
    modules['AllStudies'] = (group, tmp)
    done = set()

    def compile_one(name):
        name = name.replace('«', '').replace('»', '')
        if name in done or name == 'Mathlib' or name.startswith('Mathlib.'):
            return
        require(name in modules, f'Unknown dependency {name}')
        file, base = modules[name]
        for dep in re.findall(r'(?m)^import ([\w.«»]+)', file.read_text()):
            compile_one(dep)
        dst = obj / (name.replace('.', '/') + '.olean')
        dst.parent.mkdir(parents=True, exist_ok=True)
        cmd = ['lean', '--root=' + str(base), '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
               '-o', str(dst), str(file)]
        proc = subprocess.run(cmd, cwd=tmp, env=env, text=True, capture_output=True)
        log = proc.stdout + proc.stderr
        if proc.returncode:
            print(log)
            raise RuntimeError(f'Compilation failed for {name}')
        if name != TARGET:
            require('sorryAx' not in log and 'declaration uses `sorry`' not in log, f'Incomplete proof in {name}')
        reports = audit(log)
        if name == 'AllStudies':
            require(set(reports) == set(PRINCIPAL), 'Missing joint axiom report')
            print(log.strip())
        done.add(name)
        print(f'{len(done):2} {name} passed', flush=True)

    compile_one(TARGET)
    compile_one('AllStudies')
    require(len(done) == count + 2, 'Some modules were not compiled')
    print(f'Joint audit passed for the pinned target and {count} research modules.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('formal_conjectures', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='prime-series-') as name:
        build(Path(__file__).resolve().parent, args.formal_conjectures.resolve(), Path(name))


if __name__ == '__main__':
    main()
