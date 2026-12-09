"""Draw the diameter curve and the certified degree intervals (ReportLab)."""
from fractions import Fraction
from pathlib import Path
from reportlab.graphics import renderSVG
from reportlab.graphics.shapes import Drawing, Line, PolyLine, Rect, String
from reportlab.lib.colors import HexColor

# Signs for the two small brackets are computed with exact rational arithmetic.
def score(x):
    t = 2 - x
    return 27*t**3*(x**6-1) - (2-t**3)**3


def locate(left, right):
    a, b = Fraction(left, 10**6), Fraction(right, 10**6)
    assert score(a) * score(b) < 0
    initial = score(a) > 0
    for _ in range(40):
        m = (a + b) / 2
        if (score(m) > 0) == initial:
            a = m
        else:
            b = m
    return float((a + b) / 2)


L, U = locate(1006564, 1006565), locate(1790976, 1790977)
BLACK, MUTED, GRID, TEAL, GOLD = [HexColor(s) for s in
    ("#152b36", "#526772", "#d6dfe1", "#00796f", "#b95414")]
WHITE = HexColor("#ffffff")
d = Drawing(880, 480)
d.add(Rect(0, 0, 880, 480, fillColor=WHITE, strokeColor=None))


def txt(x, y, s, size=11, color=BLACK, bold=False, align="start"):
    d.add(String(x, y, s, fontSize=size, fontName="Helvetica-Bold" if bold else "Helvetica",
                 fillColor=color, textAnchor=align))


def line(x, y, u, v, color=GRID, width=0.7, dash=None):
    d.add(Line(x, y, u, v, strokeColor=color, strokeWidth=width, strokeDashArray=dash))


def X(r):
    return 64+756*(r-1)


def Y(value):
    return 154+176*value


def D(r):
    return (r**3+1)**(1/3) - (r**3-1)**(1/3)


txt(32, 444, "When is the minimum degree three or four?", 24, bold=True)
txt(33, 418, "Erdos #1048   /   Open components of the monic polynomial sublevel set", 12, MUTED)
line(64, 390, 94, 390, TEAL, 2.6)
txt(103, 386, "Exact component diameter for z^3 - r^3", 12)
line(425, 390, 455, 390, GOLD, 2.0, [5, 3])
txt(466, 386, "Maximum diameter allowed:  2 - r", 12)
for tick in (0, .25, .5, .75, 1, 1.25):
    line(64, Y(tick), 820, Y(tick))
    txt(54, Y(tick)-4, f"{tick:g}", 10, MUTED, align="end")
for tick in (1, 1.25, 1.5, 1.75, 2):
    line(X(tick), 150, X(tick), 154, MUTED)
    txt(X(tick), 135, f"{tick:g}", 10, MUTED, align="middle")
# A cubic mesh resolves the vertical tangent near r = 1. Curves are illustrative.
pts = []
for j in range(701):
    r = 1 + (j/700)**3
    pts.extend([X(r), Y(D(r))])
d.add(PolyLine(pts, strokeColor=TEAL, strokeWidth=2.6, fillColor=None))
line(X(1), Y(1), X(2), Y(0), GOLD, 2, [5, 3])
for r in (L, U):
    line(X(r), 154, X(r), Y(2-r), TEAL, 0.8, [3, 3])
txt(832, 137, "r", 12)
txt(32, 105, "Proved minimum degree", 13, bold=True)
d.add(Rect(X(1), 74, X(2)-X(1), 17, strokeColor=None, fillColor=HexColor("#e9edee")))
d.add(Rect(X(L), 74, X(U)-X(L), 17, strokeColor=None, fillColor=TEAL))
d.add(Rect(X(15/8), 74, X(48/25)-X(15/8), 17, strokeColor=None, fillColor=GOLD))
txt((X(L)+X(U))/2, 77, "3", 12, WHITE, True, "middle")
txt((X(15/8)+X(48/25))/2, 77, "4", 12, WHITE, True, "middle")
txt(X(L), 57, f"{L:.6f}", 10, TEAL)
txt(X(U), 57, f"{U:.6f}", 10, TEAL, align="end")
txt((X(15/8)+X(48/25))/2, 57, "1.875 to 1.92", 10, GOLD, align="middle")
txt(32, 24, "Gray: minimum degree not determined here. The rightmost cubic cutoff is specific to z^3 - r^3.", 11, MUTED)
renderSVG.drawToFile(d, str(Path(__file__).with_name("phase.svg")))
