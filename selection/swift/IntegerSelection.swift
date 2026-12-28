import CIntegerSelection

public enum IntegerSelection {
    public struct Row: Sendable {
        public let score: Int64
        public let group: Int32
        public let preferred, protected: Bool
        public init(score: Int64, group: Int32 = -1, preferred: Bool = false, protected: Bool = false) {
            self.score = score
            self.group = group
            self.preferred = preferred
            self.protected = protected
        }
    }
    public struct Edge: Sendable {
        public let a, b: Int32
        public let cost: Int64
        /// Omit cost for a hard conflict. Positive costs are in weighted score units.
        public init(_ a: Int32, _ b: Int32, cost: Int64 = -1) {
            self.a = a
            self.b = b
            self.cost = cost
        }
    }
    public struct Value: Equatable, Sendable {
        public let protectedCount, repeats, shortfall: Int
        public let utility: Int64
        fileprivate init(_ v: isc_value) {
            protectedCount = Int(v.protected_count)
            repeats = Int(v.repeats)
            shortfall = Int(v.shortfall)
            utility = v.utility
        }
    }
    public struct Answer: Sendable {
        public let indices: [Int]?
        public let value, bound: Value?
        public let complete: Bool
        public let nodes: UInt64
    }
    public enum Failure: Error { case invalidInput, overflow }

    /// Synchronous CPU search. Run off the UI thread. Indices refer to this call's rows.
    public static func solve(_ rows: [Row], weights: [Int32], quotas: [Int32],
                             hardSpacing: Bool = false, hardQuotas: Bool = false,
                             edges: [Edge] = [], pinned: [Int32] = [], warm: [Int32] = [],
                             nodes: UInt64 = 100_000) throws -> Answer {
        let k = weights.count
        guard (1...32).contains(k), (k...128).contains(rows.count),
              quotas.count == k, pinned.count <= k, edges.count <= 8128,
              warm.isEmpty || warm.count == k else { throw Failure.invalidInput }
        let data = rows.map { isc_row(score: $0.score, group: $0.group,
                                      preferred: $0.preferred ? 1 : 0, protected_item: $0.protected ? 1 : 0) }
        let pairs = edges.map { isc_edge(a: $0.a, b: $0.b, cost: $0.cost) }
        var output = [Int32](repeating: 0, count: k)
        var result = isc_result()
        let flags: Int32 = (hardSpacing ? 1 : 0) | (hardQuotas ? 2 : 0)
        let code = warm.withUnsafeBufferPointer { buffer in
            isc_select_v1(data, Int32(data.count), weights, quotas, Int32(k), flags,
                          pairs, Int32(pairs.count), pinned, Int32(pinned.count),
                          warm.isEmpty ? nil : buffer.baseAddress, nil, nodes,
                          { _ in Task.isCancelled ? 1 : 0 }, nil, &output, &result)
        }
        if code == -2 { throw Failure.overflow }
        guard code == 0 else { throw Failure.invalidInput }
        let found = result.found != 0
        return Answer(indices: found ? output.map(Int.init) : nil,
                      value: found ? Value(result.value) : nil,
                      bound: found || result.complete == 0 ? Value(result.bound) : nil,
                      complete: result.complete != 0, nodes: result.nodes)
    }
}
