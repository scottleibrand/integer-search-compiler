#ifndef ISC_SELECTION_H
#define ISC_SELECTION_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
// ABI v1: arrays use dense zero-based candidate indices. No retained pointers.
// Maximum 128 rows, 32 positions. group -1 is exempt from spacing.
typedef struct { int64_t score; int32_t group, preferred, protected_item; } isc_row;
typedef struct { int32_t a, b; int64_t cost; } isc_edge; // -1 = incompatible
typedef struct { int32_t protected_count, repeats, shortfall; int64_t utility; } isc_value;
typedef struct { isc_value value, bound; uint64_t nodes; int32_t found, complete; } isc_result;
typedef int32_t (*isc_stop)(void *context);
enum { ISC_NO_REPEAT = 1, ISC_REQUIRE_QUOTAS = 2 };
// weights[k] nonnegative nonincreasing, quotas[k] cumulative targets (0 = none).
// pinned[p] must be unique. Optional warm[k] and exclude[k] are complete lists.
// nodes > 0; stop may be NULL. Returns 0 on success, -1 for invalid input,
// -2 for unsafe arithmetic. Read output[k] only when found is true.
int32_t isc_select_v1(const isc_row *rows, int32_t n, const int32_t *weights,
    const int32_t *quotas, int32_t k, int32_t flags, const isc_edge *edges, int32_t m,
    const int32_t *pinned, int32_t p, const int32_t *warm, const int32_t *exclude,
    uint64_t nodes, isc_stop stop, void *context, int32_t *output, isc_result *result);
#ifdef __cplusplus
}
#endif
#endif
