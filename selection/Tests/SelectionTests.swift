import XCTest
import IntegerSelection

final class SelectionTests: XCTestCase {
    typealias S = IntegerSelection
    func testSlate() throws {
        var rows = [S.Row]()
        let groups: [Int32] = [0,0,0,1,2,1,2,2]
        for (i, g) in groups.enumerated() {
            rows.append(S.Row(score: 90 - 5 * Int64(i), group: g, preferred: i == 2))
        }
        let answer = try S.solve(rows, weights: [5,4,3,2,1], quotas: [0,0,1,0,0],
                                 hardSpacing: true, hardQuotas: true)
        XCTAssertTrue(answer.complete)
        XCTAssertEqual(answer.value?.utility, 1215)
        XCTAssertEqual(answer.indices, [0,3,2,4,1])
        let capped = try S.solve(rows, weights: [2,1], quotas: [0,0], pinned: [0],
                                 warm: [0,4], nodes: 1)
        XCTAssertFalse(capped.complete)
        XCTAssertEqual(capped.indices, [0,3])
        XCTAssertGreaterThanOrEqual(capped.bound!.utility, capped.value!.utility)
    }
    func testLimits() throws {
        let rows = [S.Row(score: 1), S.Row(score: 2)]
        let answer = try S.solve(rows, weights: [1,1], quotas: [0,0], edges: [.init(0,1)])
        XCTAssertTrue(answer.complete)
        XCTAssertNil(answer.indices)
        XCTAssertThrowsError(try S.solve(rows, weights: [1], quotas: []))
        XCTAssertThrowsError(try S.solve([.init(score: .max)], weights: [2], quotas: [0]))
    }
}
