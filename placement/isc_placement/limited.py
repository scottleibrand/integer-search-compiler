"""One CP-SAT search that returns on time, whatever the solver does.

CP-SAT looks at its time limit between steps, and some steps can be long. So the search runs in
a thread. If it does not end shortly after its limit, the caller gets the best solution that the
solver has reported and the solver is told to stop. It then ends by itself, while the caller
goes on. Until it has, it still uses the model, which must not change any more: see `late`.
"""
from threading import Thread

ALLOWANCE = 0.3     # Seconds. CP-SAT is often a few hundredths late on a busy computer.


class Answer:
    """What the solver found. lower is a proved bound on the objective, which is minimized."""
    late, lower, status, solution = False, 0, "UNKNOWN", None

    def value(self, x):
        return x if type(x) is int else self.solution[x.index]


def limited(model, seconds, workers, first=False):
    """Solve model. first stops at any solution."""
    from ortools.sat.python import cp_model
    solver, seen, end = cp_model.CpSolver(), [], {}
    solver.parameters.num_workers = workers
    solver.parameters.max_time_in_seconds = max(seconds, 0)
    if first:
        solver.parameters.stop_after_first_solution = True

    class Keep(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            response = self.response_proto      # Its fields are only views, so keep it while copying.
            seen[:] = [list(response.solution)]

    def work():
        try:
            end["status"] = solver.status_name(solver.solve(model, keep))
        except BaseException as e:      # Raised again where the caller can see it.
            end["error"] = e
    keep, thread = Keep(), Thread(target=work, name="cp-sat")
    thread.start()
    thread.join(max(seconds, 0)+ALLOWANCE)
    if thread.is_alive():
        solver.stop_search()
        thread.join(ALLOWANCE/2)
    answer = Answer()
    if thread.is_alive():
        answer.late = True
        if seen:
            answer.status, answer.solution = "FEASIBLE", seen[0]
        return answer
    if "error" in end:
        raise end["error"]
    response = solver.response_proto
    answer.status, answer.lower = end["status"], response.inner_objective_lower_bound
    if answer.status in ("OPTIMAL", "FEASIBLE"):
        answer.solution = list(response.solution)
    return answer
