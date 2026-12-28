# Programming

Select a PDF to read or a source to inspect the proofs. The [semester guide](../README.md#rebuild-and-check) explains how to render the Verso edition.

| Book | PDF | Lean and Verso | Chapters | Results | Solved problems |
|:--|:--|:--|--:|--:|--:|
| Programming in C++ | [Read](Cpp.pdf) | [Cpp.lean](Programming/Cpp.lean) | 12 | 36 | 12 |
| Programming in Python | [Read](Python.pdf) | [Python.lean](Programming/Python.lean) | 16 | 49 | 16 |
| Programming in C | [Read](C.pdf) | [C.lean](Programming/C.lean) | 20 | 61 | 20 |

[Result index](../Verification.md)

### Run the examples

From this directory with a C17 compiler, a C++17 compiler and Python 3.10 or newer, run

    cc -std=c17 -Wall -Wextra -pedantic measurements.c -o measurements
    ./measurements
    c++ -std=c++17 -Wall -Wextra -pedantic instrument.cpp -o instrument
    ./instrument
    python observatory.py

Keep assertions enabled. C uses a temporary stream for its file example. The tests check concrete runs. The theorems prove properties of the companion Lean models.
