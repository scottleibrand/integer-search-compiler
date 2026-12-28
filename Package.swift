// swift-tools-version: 5.9
import PackageDescription

let package = Package(
    name: "IntegerSearch",
    products: [.library(name: "IntegerSelection", targets: ["IntegerSelection"])],
    targets: [
        .target(name: "CIntegerSelection", path: "selection/native"),
        .target(name: "IntegerSelection", dependencies: ["CIntegerSelection"], path: "selection/swift"),
        .testTarget(name: "SelectionTests", dependencies: ["IntegerSelection"], path: "selection/Tests")
    ],
    cxxLanguageStandard: .cxx17
)
