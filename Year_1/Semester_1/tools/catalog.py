"""Editorial data and parsing shared by print, navigation and result indexes."""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# Volume, title, subtitle, palette, figure label, interpretation, paths.
BOOKS = {
"C": ("11", "Programming in C", "From sensor counts to motion", "235979",
    "From velocity readings to distance",
    "Suppose speed increases linearly from zero to six metres per second over three seconds. At whole seconds, the readings are 0, 2, 4 and 6. The average speed on each successive interval is 1, 3 and 5 m/s. Multiply by one second per interval and add the areas to obtain nine metres.",
    [("Understand a value", [1,2,3,4,5], "Follow the path from a source file to a computed measurement."),
     ("Follow the storage", [6,7,8,9,10,11,12,13,14], "Track how a function sees a value, how long that value lives and which operations are valid."),
     ("Assemble an experiment", [15,16,17,18,19,20], "Combine partial results and make the assumptions of a numerical experiment explicit.")]),
"Differential": ("01", "Differential Calculus", "Local change and global bounds", "006B65",
    "From a chord to the tangent",
    "The graph is y = x². The chord from (1, 1) to (2, 4) rises by three. The tangent at the first point rises by two per unit of horizontal distance. Move the second point to 1 + h and the difference of slopes is exactly h. Chapter 2 explains why this comparison requires h to be nonzero.",
    [("Build a derivative", [1,2,3,4,5], "Start with a sensor reading, then turn a difference quotient into a reusable rule."),
     ("Reconstruct a motion", [4,7,8,9,12], "Pass from instantaneous observations to a bound over a whole interval."),
     ("Design and error", [2,6,9,10,11], "Use a tangent to compare an estimate with an attainable optimum.")]),
"Integral": ("02", "Integral Calculus", "Accumulation, work and infinite sums", "225590",
    "What the rectangles leave out",
    "Four left rectangles approximate the area below y = x on the unit interval. Their areas total 3/8. The four missing triangles contribute 1/8 altogether. Halving the width halves the missing area, a fact that will turn a drawing into a limit in Chapter 1.",
    [("From strips to area", [1,2,3,4], "Use signed area to understand the direction of an integral."),
     ("Choose a method", [3,5,6,7,8,9], "Identify the derivative hidden in a rate before choosing a substitution or a product rule."),
     ("Control the remainder", [1,10,11,12,13], "Quantify what is lost by replacing an infinite procedure with a finite computation.")]),
"RealAnalysis": ("03", "Real Analysis", "From error bounds to fixed points", "694183",
    "A sequence inside an error band",
    "The markers show the partial sums 1 − 2⁻ⁿ. The boundary at 1 is their limit. The last points lie strictly inside the band of radius 1/8. At n = 3 the error equals the radius, so a strict inequality first holds at n = 4. This endpoint matters in a proof with quantifiers.",
    [("Why limits exist", [1,2,3,4,5], "Make a tolerance precise, then use completeness to produce a candidate limit."),
     ("Continuous change", [3,6,7,8,9], "Connect control of inputs to roots, derivatives and the recovery of an accumulated quantity."),
     ("Beyond the line", [3,4,10,11,12], "Look for a common cutoff and a contraction estimate that works for every starting point.")]),
"Laws": ("04", "Laws of Physics", "Energy, fields and matter", "984325",
    "Extracting acceleration from positions",
    "For a cart with x(t) = t², successive one-second intervals give displacements 1, 3 and 5 metres. Their differences are both two metres. Dividing by the squared time step gives 2 m/s². The positions alone change if the sensor is moved. These second differences survive the shift.",
    [("From motion to heat", [1,2,3,5,6], "Recognize how energy changes form without losing track of signs."),
     ("Build an instrument", [4,7,8,9,10,11,12], "Connect field models and circuit readings to optical measurements."),
     ("Investigate a threshold", [3,13,14,15,16], "Use constraints on possible states to interpret modern experiments.")]),
"Mechanics": ("05", "Mechanics and Waves", "From measured motion to sound", "086679",
    "A circle of oscillator states",
    "Plot velocity vertically against angular frequency times displacement horizontally. A radius of five allows states (3, 4) and (3, −4). A position observation cannot distinguish them. The sign of the velocity selects the direction of travel. Chapter 15 derives the circle from a sinusoidal motion.",
    [("Predict a trajectory", [1,2,3,4,5,6], "Choose coordinates, record the constraints and solve for a motion."),
     ("Change the system boundary", [7,8,9,10,11,12], "Compare energy, momentum and torque in different choices of system."),
     ("Read a signal", [13,14,15,16,17], "Move from periodic motion through travelling waves to a distance measurement.")]),
"Models": ("06", "Physical Models", "Measurement and inference in Lean 4", "514A92",
    "Energy loss versus velocity",
    "For a unit oscillator with linear drag, the rate of change of x² + v² is −2kv². The plotted rate uses k = 1/2. It touches zero when the velocity is zero. A zero rate at a turning point is compatible with a decrease over the rest of the cycle. Chapter 13 proves the differential identity.",
    [("Calibrate", [1,2,3,5], "Recover a parameter and check which observations remove a bias."),
     ("Account for losses", [4,6,7,8,13], "Track what an update, a leak or a connection does to a balance."),
     ("Indirect observation", [1,9,10,11,12], "Distinguish the quantity read by an instrument from the quantity inferred.")]),
"Cpp": ("07", "Programming in C++", "Contracts for a measuring instrument", "285462",
    "The boundary of an eight-bit dial",
    "The next positions for inputs 252, 253, 254, 255 and 256 are 253, 254, 255, 0 and 1. The jump is an explicit remainder operation. The diagram connects discrete readings only to make the boundary visible. Chapter 2 identifies the exact interval where ordinary addition still works.",
    [("Trust an expression", [1,2,3,4], "Identify types, possible values and the promise a function makes."),
     ("Follow a state", [3,5,6,10], "Look for the quantity preserved by one step and the quantity that makes progress."),
     ("Process a record", [4,7,8,9,11,12], "Read structured data safely and combine partial results.")]),
"Python": ("08", "Programming in Python", "A working observatory", "84501C",
    "A schedule in two units",
    "Each additional whole minute adds sixty seconds. The plotted points include the seven-minute exposure of Chapter 1, where the output is 420. If a schedule is split into two blocks, the two converted lengths add to the same total. Rebinding a name later leaves that earlier result intact.",
    [("Build a computation", [1,2,3,4,5], "Trace names, branch decisions and the creation of new sequences."),
     ("Process a collection", [5,6,7,8,9], "Pay attention to how many entries a transformation can return."),
     ("Investigate a program", [2,8,10,11,12,13,14,15,16], "Use small observations to test a general contract and its limits.")]),
"Chemistry": ("09", "General Chemistry", "Conservation and chemical change", "20704D",
    "Finding the limiting supply",
    "Each mole of reaction consumes two moles of A and one of B. With three moles of B available, the extent grows as half the supply of A up to six moles of A. Past the corner, adding A cannot raise the extent. The change in slope marks the switch in limiting reactant.",
    [("Count particles", [1,2,3,4,5,17], "Connect measured mass and charge to a molecular formula."),
     ("Plan a mixture", [5,6,7,8,9,18], "Separate the limiting supply from concentration and thermal effects."),
     ("Compare states", [9,10,11,12,13,14,15,16], "Distinguish a balance between states from a rate of approach to equilibrium.")]),
"LinearAlgebra": ("10", "Linear Algebra", "Coordinates, maps and invariants", "773F5B",
    "Two equations, one intersection",
    "The lines x + y = 3 and x − y = 1 intersect at (2, 1). Adding the two equations gives 2x = 4. Keep the first equation while replacing the second and the same point remains the only solution. Discarding the first would leave an entire vertical line.",
    [("Solve and interpret", [1,2,3,4,5], "Move from equations to the geometry of their solution sets."),
     ("Audit a transformation", [4,5,6,7,8,9], "Check which directions survive a map and when it has an inverse."),
     ("Measure and fit", [3,4,8,10,11,12,13,14,15], "Use coordinates to compare lengths, areas and projection errors.")]),
}

def parse(key):
    f = next(ROOT.glob('0*/*/'+key+'.lean'))
    raw = f.read_text(encoding='utf-8')
    chapters = []
    for block in raw.split('/-!')[1:]:
        doc, code = block.split('-/',1)
        doc=doc.strip()
        code=re.sub(r'(?m)^end [\w.]+\s*$', '',code).strip()
        if doc.startswith('# '):
            title, txt=doc.split('\n',1)
            intro,scope=txt.split('**Scope.**')
            chapter=dict(title=title.split('. ',1)[1],intro=intro.strip(),scope=' '.join(scope.split()),code=code,items=[])
            chapters.append(chapter)
        elif doc.startswith('**'):
            label,txt=doc[2:].split('.**',1)
            name=re.search(r'(?m)^(?:theorem|lemma)\s+([^\s:(]+)',code)[1]
            chapter['items'].append(dict(name=name,kind=label,text=txt.strip(),code=code))
    return f,chapters

if __name__ == '__main__':
    for key in BOOKS:
        f,ch=parse(key)
        print(key,len(ch),sum(len(c['items']) for c in ch),max(len(c['scope']) for c in ch))

