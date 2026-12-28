"""Export a fixed policy as a standalone C++17 build with a versioned C ABI."""
from pathlib import Path
from . import Selection


def emit_policy(directory, slots, **policy):
    """Bake weights, prefix targets and hard/soft modes into a build.

    Rows, conflicts, pins, warm starts and work budgets remain runtime inputs.
    """
    if not policy.keys() <= {'weights', 'quotas', 'hard_spacing', 'hard_quotas'}:
        raise ValueError('only slot policy can be compiled here')
    plan = Selection([], slots, **policy)
    root = Path(__file__).resolve().parent
    target = Path(directory)
    target.mkdir(parents=True,exist_ok=True)
    def constants(values):
        return ','.join(map(str,values))
    signature = """int32_t isc_policy_v1(const isc_row *rows, int32_t n, const isc_edge *edges, int32_t m,
    const int32_t *pinned, int32_t p, const int32_t *warm, uint64_t nodes,
    isc_stop stop, void *context, int32_t *output, isc_result *result)"""
    header = (root/'native/include/isc_selection.h').read_text()
    extra = f'\n#define ISC_POLICY_SLOTS {slots}\n{signature};\n'
    insertion = header.rindex('#ifdef __cplusplus')
    (target/'isc_selection.h').write_text(header[:insertion]+extra+header[insertion:])
    (target/'selection.cpp').write_text((root/'native/selection.cpp').read_text()+f"""
extern "C" {signature} {{
    constexpr int32_t weights[] = {{{constants(plan.weights)}}};
    constexpr int32_t targets[] = {{{constants(plan._targets)}}};
    return isc_select_v1(rows, n, weights, targets, ISC_POLICY_SLOTS, {plan.flags},
                         edges, m, pinned, p, warm, nullptr, nodes, stop, context, output, result);
}}
""")
    (target/'LICENSE').write_text((root.parent/'LICENSE').read_text())
