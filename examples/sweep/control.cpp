// Independent reference implementations for finite binary data in bench.py.
// One scans every sorted observation, the other groups equal keys in a hash map.
#include <algorithm>
#include <cstdint>
#include <unordered_map>
#include <utility>
#include <vector>

using Count = std::int64_t;
struct Group {
    double score;
    Count total, positives;
};

extern "C" double control(Count n, const Count* y, const double* s, int grouped) {
    std::vector<Group> work;
    Count p = 0;
    if (grouped) {
        std::unordered_map<double, std::pair<Count, Count>> by_score;
        for (Count i = 0; i < n; ++i) {
            auto& x = by_score[s[i]];
            ++x.first;
            x.second += y[i];
            p += y[i];
        }
        work.reserve(by_score.size());
        for (auto& x : by_score)
            work.push_back({x.first, x.second.first, x.second.second});
    } else {
        work.reserve(n);
        for (Count i = 0; i < n; ++i) {
            work.push_back({s[i], 1, y[i]});
            p += y[i];
        }
    }
    std::sort(work.begin(), work.end(), [](const Group& a, const Group& b) {
        return a.score < b.score;
    });
    std::pair<double, double> best{-1, -1};
    Count tn = 0, tp = p;
    double answer = 0;
    for (std::size_t j = 0; j < work.size(); ++j) {
        auto& item = work[j];
        if (!j || item.score != work[j-1].score) {
            double a = double(tp) / std::max<Count>(1, p);
            double b = double(tn) / std::max<Count>(1, n-p);
            auto key = std::make_pair(std::min(a,b), (a+b)/2);
            if (key > best) {
                best = key;
                answer = item.score;
            }
        }
        tn += item.total - item.positives;
        tp -= item.positives;
    }
    return answer;
}
