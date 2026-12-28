"""Run the worked examples with Python 3.10 or newer."""


# 01. Names, values and units
minutes = 7
seconds = 60 * minutes
minutes = minutes + 1
assert seconds == 420 and minutes == 8


# 02. A function for camera bias
def correct(raw, bias=12):
    return raw - bias

assert correct(8) == -4
assert correct(8, bias=3) == 5


# 03. Missing data and branch order
def corrected_or_none(raw):
    if raw is None:
        return None
    return correct(raw)

assert corrected_or_none(None) is None
assert corrected_or_none(0) == -12


# 04. Strings and orientation
def mirror(label):
    return label[::-1]

assert mirror("AB" + "17") == "71BA"
assert mirror(mirror("EAST")) == "EAST"


# 05. Lists, slices and snapshots
def partition(xs, k):
    return xs[:k], xs[k:]

frames = [3, 5, 8]
first, rest = partition(frames, 2)
alias = frames
alias.append(13)
assert first + rest == [3, 5, 8]
assert len(frames) == 4


# 06. Comprehensions as transformations
def calibrate(xs, bias):
    return [correct(x, bias) for x in xs]

assert calibrate([10, 12, 15], 12) == [-2, 0, 3]


# 07. Thresholds and selection
def keep(xs, cutoff):
    return [x for x in xs if x >= cutoff]

assert keep([1, 4, 5, 4], 4) == [4, 5, 4]
assert keep([], 4) == []


# 08. Pairs and synchronized iteration
def synchronize(left, right):
    return list(zip(left, right))

pairs = synchronize([3, 4, 5], [7, 8])
assert pairs == [(3, 7), (4, 8)]


# 09. Dictionaries and frequency tables
def histogram(channels):
    counts = {}
    for key in channels:
        counts[key] = counts.get(key, 0) + 1
    return counts

assert histogram([3, 8, 3]) == {3: 2, 8: 1}
assert histogram([]) == {}


# 10. Recursion and the first detection
def first_hit(xs, cutoff):
    if not xs:
        return None
    if xs[0] >= cutoff:
        return xs[0]
    return first_hit(xs[1:], cutoff)

assert first_hit([1, 9, 8], 5) == 9


# 11. Iteration and the cost of a search
def scan(xs, cutoff):
    for x in xs:
        if x >= cutoff:
            return x
    return None

assert scan([], 3) is None
assert scan([1, 9, 8], 5) == first_hit([1, 9, 8], 5)


# 12. Files and rejected records
from io import StringIO

def read_frames(lines):
    good, bad = [], 0
    for line in lines:
        try:
            good.append(int(line))
        except ValueError:
            bad += 1
    return good, bad

with StringIO("7\nbad\n-4\n") as stream:
    assert read_frames(stream) == ([7, -4], 1)


# 13. Objects with value semantics
from dataclasses import dataclass

@dataclass(frozen=True)
class Report:
    good: int
    bad: int

    def merge(self, other):
        return Report(self.good + other.good,
                      self.bad + other.bad)

assert Report(3, 1).merge(Report(2, 0)) == Report(5, 1)


# 14. Inheritance and a stricter instrument
@dataclass(frozen=True)
class Sensor:
    cutoff: int

    def accepts(self, x):
        return x >= self.cutoff

class StrictSensor(Sensor):
    def accepts(self, x):
        return x > self.cutoff

assert Sensor(4).accepts(4)
assert not StrictSensor(4).accepts(4)


# 15. Halving a search interval
def lower_bound(xs, cutoff):
    lo, hi = 0, len(xs)
    while lo < hi:
        mid = (lo + hi) // 2
        if xs[mid] < cutoff:
            lo = mid + 1
        else:
            hi = mid
    return lo

assert lower_bound([2, 4, 4, 9], 4) == 1
assert lower_bound([2, 4, 4, 9], 10) == 4
assert lower_bound([], 0) == 0


# 16. An end-to-end observing run
def process(stream, bias, cutoff):
    xs, bad = read_frames(stream)
    hits = keep(calibrate(xs, bias), cutoff)
    return hits, Report(len(xs), bad)

with StringIO("14\n?\n17\n6\n17\n") as stream:
    result = process(stream, 12, 5)
    assert result == ([5, 5], Report(4, 1))
