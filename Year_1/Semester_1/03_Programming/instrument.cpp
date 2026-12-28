#include <cassert>
#include <cstdint>
#include <string>
#include <vector>
#include <utility>
#include <sstream>
#include <algorithm>
#include <numeric>

using U = std::uint32_t;
using Wide = std::uint64_t;

std::pair<U, U> split_time(U s) {
    return {s / 60, s % 60};
}

U advance(U x) {
    return static_cast<U>((Wide{x} + 1) % 256);
}

U gap(U a, U b) {
    return a < b ? b - a : a - b;
}

U clip(U x, U ceiling) {
    return std::min(x, ceiling);
}

std::pair<U,U> chunks(U s) {
    U q = 0;
    while (s >= 60) { s -= 60; ++q; }
    return {q, s};
}

Wide pulse(U n) {
    if (n == 0) return 0;
    return Wide{n} + pulse(n-1);
}

std::size_t highs(const std::string& s) {
    std::size_t n = 0;
    for (char c : s) if (c == 'H') ++n;
    return n;
}

struct Pair { U left, right; };
Pair shift(Pair p, U d) {
    return {p.left + d, p.right + d};
}

U read_at(const std::vector<U>& x, std::size_t i) {
    return i < x.size() ? x[i] : 0;
}

class Level {
    U n = 0;
public:
    void raise() { if (n < 10) ++n; }
    U value() const { return n; }
};

Wide total(const std::vector<U>& v) {
    return std::accumulate(v.begin(), v.end(), Wide{0});
}

Wide score(std::istream& in) {
    Wide sum = 0;
    U x;
    while (in >> x) sum += clip(x, 10);
    return sum;
}

int main() {
    assert((split_time(125) == std::pair<U,U>{2,5}));
    assert(advance(255) == 0 && advance(12) == 13);
    assert(gap(10,4) == gap(4,10) && gap(4,10) == 6);
    assert(clip(clip(21,8),8) == 8);
    assert(chunks(179) == split_time(179));
    assert(pulse(4) == 10);
    assert(highs("LHH?") == 2 && highs("") == 0);
    assert(shift({3,5},7).right == 12);
    assert(read_at({4,9},1) == 9 && read_at({4,9},2) == 0);
    Level l; for (int i=0;i<15;++i) l.raise(); assert(l.value()==10);
    assert(total({2,3,7}) == total({2})+total({3,7}));
    std::istringstream input("5 40 stop 9"); assert(score(input)==15);
}
