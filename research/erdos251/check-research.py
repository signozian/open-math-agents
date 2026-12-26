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
           'divisor-weights', 'stable-words', 'hankel-sieve', 'joint-sieve', 'cluster-density', 'short-history', 'semiprime-words', 'prime-cantor', 'position-thresholds', 'position-reports', 'prime-thinning', 'prime-erasures')
PRINCIPAL = (
    'Dichotomy251.single_trial_iff', 'OneGap251.pinned_iff', 'RankClass251.pinned',
    'Cell251.target_frequency', 'Cell251.fixed_rule', 'Spectrum251.online_pinned',
    'Spectrum251.logarithmic_pinned', 'Boolean251.direct_pinned',
    'Boolean251.fixed_thresholds', 'Divisor251.Growth.half_plane',
    'Divisor251.survivor_bound', 'Window251.weighted_code',
    'Window251.weighted_stability', 'Window251.true_word', 'Window251.pivot_pinned',
    'Hankel251.zero_free', 'Hankel251.coeff_eq', 'Hankel251.no_pole',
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
